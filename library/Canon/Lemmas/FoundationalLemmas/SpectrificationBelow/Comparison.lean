import Canon.Lemmas.FoundationalLemmas.Spectrification.LocalizationBelowExistence
import Canon.Lemmas.InfinityCat.PointwiseInvertible

/-!
# Comparison of the localizations below different levels

A transformation of prespectrum objects into values with pullback squares below `n` is given by
its restriction to `Q_n`. So the localizations `L_n` come with natural transformations
`1 ⟶ L_n ⟶ L_m` for `n ≤ m`, two localizations at one level are naturally equivalent, and `L_n`
inverts the morphisms that are invertible on `Q_n`.

## Main results

* `exists_natTrans_over_restriction`: transformations over a given one on `Q_n`.
* `exists_natTrans_unit`, `exists_natTrans_of_le`: `1 ⟶ L_n ⟶ L_m`.
* `exists_isInvertibleEdge_natTrans`: uniqueness of `L_n` up to natural equivalence.
* `isIso_map_of_isIso_restrictBelow`: the morphisms that `L_n` inverts.
* `essImage_le_of_le`, `nonempty_comp_iso_of_le`: a spectrum below `m` is one below `n ≤ m`, and
  `L_m L_n ≅ L_m ≅ L_n L_m`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.SpectrificationBelow

open SSet FoundationalLemmas.Spectrification InfinityCat

/-- A morphism between two objects into which `R` is bijective on morphisms is invertible when
its image is. -/
theorem isIso_of_bijective {Q B : Type*} [Category Q] [Category B] (R : Q ⥤ B) {X Y : Q}
    (hX : ∀ Z, Function.Bijective fun f : Z ⟶ X ↦ R.map f)
    (hY : ∀ Z, Function.Bijective fun f : Z ⟶ Y ↦ R.map f) (f : X ⟶ Y) [IsIso (R.map f)] :
    IsIso f := by
  obtain ⟨g, hg⟩ := (hX Y).2 (inv (R.map f))
  simp only at hg
  exact ⟨g, (hX X).1 (by simp [hg]), (hY Y).1 (by simp [hg])⟩

variable {C : SSet.{u}} {n m : ℤ}
  {L L' : (prespectrumObjects C : SSet.{u}) ⟶ (prespectrumObjects C : SSet.{u})}

/-- The prespectrum objects of a quasi-category form a quasi-category. -/
theorem quasicategory_prespectrumObjects [Quasicategory C] :
    Quasicategory (prespectrumObjects C : SSet.{u}) :=
  InfinityCat.quasicategory_fullSubcomplex (X := (ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C)
    {X | ∀ i j : ℤ, i ≠ j → IsZeroVertex C (gridValue C X (i, j))}

/-- A localization inverts the morphisms that are invertible on `Q_n`. -/
theorem isIso_map_of_isIso_restrictBelow (h : IsLocalizationBelow C n L)
    {X Y : ((truncation 2).obj (prespectrumObjects C : SSet.{u})).HomotopyCategory} (f : X ⟶ Y)
    [IsIso ((restrictBelow C n).map f)] : IsIso ((hoMap L).map f) := by
  have := h.1
  have := quasicategory_prespectrumObjects (C := C)
  obtain ⟨η, h₁, -⟩ := exists_reflection_of_isLocalizationBelow h
  have hη : ∀ Z, IsIso ((restrictBelow C n).map (η.app Z)) := fun Z ↦ by
    obtain ⟨e, he⟩ := h₁ Z
    rw [he]
    infer_instance
  have : IsIso ((restrictBelow C n).map (η.app X) ≫
      (restrictBelow C n).map ((hoMap L).map f)) := by
    rw [← Functor.map_comp, ← η.naturality, Functor.map_comp]
    have := hη Y
    exact inferInstanceAs (IsIso ((restrictBelow C n).map f ≫ _))
  have := hη X
  have := IsIso.of_isIso_comp_left ((restrictBelow C n).map (η.app X))
    ((restrictBelow C n).map ((hoMap L).map f))
  have hb : ∀ X' Z, Function.Bijective
      fun g : Z ⟶ (hoMap L).obj X' ↦ (restrictBelow C n).map g := by
    intro X' Z
    obtain ⟨X', rfl⟩ := Truncated.HomotopyCategory.mk_surjective X'
    obtain ⟨Z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Z
    exact bijective_restrictBelow _ (isRightKanExtension_value h X') Z
  exact isIso_of_bijective _ (hb X) (hb Y) _

variable [Quasicategory C]

/-- Restriction to `Q_n` is bijective on the morphisms into a prespectrum object with pullback
squares below `n`. -/
theorem bijective_restrictBelow_of_hasPullbackSquaresBelow
    [Quasicategory (prespectrumObjects C : SSet.{u})]
    {Z : (prespectrumObjects C : SSet.{u}) _⦋0⦌}
    (hZ : HasPullbackSquaresBelow n (homOfVertex Z.1))
    (Y : ((truncation 2).obj (prespectrumObjects C : SSet.{u})).HomotopyCategory) :
    Function.Bijective fun f : Y ⟶ hoVertex Z ↦ (restrictBelow C n).map f := by
  obtain ⟨Y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
  exact bijective_restrictBelow Z (isRightKanExtension_of_isPullbackSquareOf _
    ((hasPullbackSquaresBelow_iff n _).1 hZ)) Y

/-- **Extensions over a given one on `Q_n`.**  Prespectrum objects given on a subobject with all
the vertices extend over a given restriction to `Q_n`, when the last vertices of the simplices
outside go to objects with pullback squares below `n`. -/
theorem exists_extension_over_restriction {B' B : SSet.{u}} (i : B' ⟶ B) [Mono i]
    (hi : ∀ w : B _⦋0⦌, ∃ w', i.app _ w' = w)
    (f : B' ⟶ (prespectrumObjects C : SSet.{u}))
    (v : B ⟶ (ihom (nerve (ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1}))).obj C)
    (hfv : f ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C = i ≫ v)
    (hf : ∀ (k : ℕ) (w : B _⦋k + 1⦌) (w' : B' _⦋0⦌), (∀ z, i.app _ z ≠ w) →
      i.app _ w' = B.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last _)).op w →
      HasPullbackSquaresBelow n (homOfVertex (f.app _ w').1)) :
    ∃ F : B ⟶ (prespectrumObjects C : SSet.{u}),
      i ≫ F = f ∧ F ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C = v := by
  have hA : ∀ w : B _⦋0⦌, w ∈ (Subcomplex.range i).obj (op ⦋0⦌) := hi
  let θ := inv (Subcomplex.toRange i) ≫ f ≫ (prespectrumObjects C).ι
  have hθ : Subcomplex.toRange i ≫ θ = f ≫ (prespectrumObjects C).ι :=
    IsIso.hom_inv_id_assoc _ _
  have hθv : ∀ (w : B _⦋0⦌) (w' : B' _⦋0⦌) (e : i.app _ w' = w),
      θ.app _ ⟨w, hA w⟩ = (f.app _ w').1 := by
    rintro _ w' rfl
    exact congrArg (fun g => g.app _ w') hθ
  obtain ⟨F, hF, hFπ⟩ := InfinityCat.IsFinalOver.exists_extension
    (π := (pre (belowInclusion.{u} n)).app C) (Subcomplex.range i) hA θ v
    (by
      rw [← cancel_epi (Subcomplex.toRange i), reassoc_of% hθ, hfv, Subcomplex.toRange_ι_assoc])
    (fun k w _ hw ↦ by
      obtain ⟨w', e⟩ := hi (B.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last _)).op w)
      convert isFinalOver_pre_belowInclusion _ (hf k w w' (fun z hz ↦ hw ⟨z, hz⟩) e) using 1
      rw [homVertexEquiv_eq_diagramVertex, diagramVertex_homOfVertex_eq]
      exact hθv _ w' e)
  have hiF : i ≫ F = f ≫ (prespectrumObjects C).ι := by
    rw [← hθ, ← hF, Subcomplex.toRange_ι_assoc]
  have hmem : Subcomplex.range F ≤ prespectrumObjects C :=
    InfinityCat.range_le_fullSubcomplex
      (P := {X | ∀ i j : ℤ, i ≠ j → IsZeroVertex C (gridValue C X (i, j))}) F fun w ↦ by
      obtain ⟨w', rfl⟩ := hi w
      refine (congrArg (· ∈ _) ?_).mpr
        ((vertex_mem_fullSubcomplex_iff_pred _ _).1 (f.app _ w').2)
      exact congrArg (·.app _ w') hiF
  refine ⟨Subcomplex.lift F hmem, (cancel_mono (prespectrumObjects C).ι).1 ?_, ?_⟩
  · rw [Category.assoc, Subcomplex.lift_ι, hiF]
  · rw [← Category.assoc, Subcomplex.lift_ι]
    exact hFπ

/-- **Transformations over a given one on `Q_n`.**  Two families of prespectrum objects with the
same restriction to `Q_n`, the second with pullback squares below `n`, are joined by a natural
transformation that is constant on `Q_n`. -/
theorem exists_natTrans_over_restriction {K : SSet.{u}}
    (a b : K ⟶ (prespectrumObjects C : SSet.{u}))
    (hab : a ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C =
      b ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C)
    (hb : ∀ k : K _⦋0⦌, HasPullbackSquaresBelow n (homOfVertex (b.app _ k).1)) :
    ∃ H : K ⊗ Δ[1] ⟶ (prespectrumObjects C : SSet.{u}), ι₀ ≫ H = a ∧ ι₁ ≫ H = b ∧
      H ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C =
        fst _ _ ≫ a ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C := by
  let W₀ : (K ⊗ Δ[1]).Subcomplex := Subcomplex.range (ι₀ : K ⟶ K ⊗ Δ[1])
  let W₁ : (K ⊗ Δ[1]).Subcomplex := Subcomplex.range (ι₁ : K ⟶ K ⊗ Δ[1])
  have bsq : Subcomplex.BicartSq (W₀ ⊓ W₁) W₀ W₁ (W₀ ⊔ W₁) := ⟨rfl, rfl⟩
  have hemp : IsEmpty (((W₀ ⊓ W₁ : (K ⊗ Δ[1]).Subcomplex) : SSet.{u}) _⦋0⦌) := by
    refine ⟨fun w ↦ ?_⟩
    obtain ⟨w, ⟨x, hx⟩, ⟨y, hy⟩⟩ := w
    have h01 : stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2) = stdSimplex.obj₀Equiv.symm 1 :=
      (congrArg Prod.snd ((ι₀_app_zero x).symm.trans (hx.trans
        (hy.symm.trans (ι₁_app_zero y)))))
    exact absurd (stdSimplex.obj₀Equiv.symm.injective h01) (by decide)
  let θ : ((W₀ ⊔ W₁ : (K ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⟶ (prespectrumObjects C : SSet.{u}) :=
    bsq.isPushout.desc (W₀.ι ≫ fst _ _ ≫ a) (W₁.ι ≫ fst _ _ ≫ b)
      (hom_ext_of_isEmpty_vertex _ _)
  have hθ₀ : Subcomplex.homOfLE bsq.le₂₄ ≫ θ = W₀.ι ≫ fst _ _ ≫ a :=
    bsq.isPushout.inl_desc _ _ _
  have hθ₁ : Subcomplex.homOfLE bsq.le₃₄ ≫ θ = W₁.ι ≫ fst _ _ ≫ b :=
    bsq.isPushout.inr_desc _ _ _
  obtain ⟨H, hH, hHπ⟩ := exists_extension_over_restriction
    (W₀ ⊔ W₁ : (K ⊗ Δ[1]).Subcomplex).ι
    (fun w ↦ by
      rcases prod_stdSimplex_one_vertex w with e | e
      · exact ⟨⟨w, Or.inl ⟨_, e.symm⟩⟩, rfl⟩
      · exact ⟨⟨w, Or.inr ⟨_, e.symm⟩⟩, rfl⟩) θ
    (fst _ _ ≫ a ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion.{u} n)).app C)
    (by
      apply bsq.isPushout.hom_ext
      · rw [reassoc_of% hθ₀]
        rfl
      · rw [reassoc_of% hθ₁, ← hab]
        rfl)
    (by
      rintro k ⟨x, t⟩ w' hw e
      have h1 : stdSimplex.asOrderHom t (Fin.last _) = 1 := by
        refine Fin.eq_one_of_ne_zero _ fun h0 ↦ hw ⟨(x, t), Or.inl ⟨x, ?_⟩⟩ rfl
        have e : t = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋k + 1⦌ ⦋1⦌ 0) :=
          SSet.stdSimplex.ext _ _ fun i ↦ le_antisymm
            (((stdSimplex.asOrderHom t).monotone (Fin.le_last i)).trans h0.le) (Fin.zero_le _)
        rw [e]
        rfl
      let y := K.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last _)).op x
      have e₁ : (K ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last _)).op
          (x, t) = (y, stdSimplex.obj₀Equiv.symm 1) :=
        Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ ↦ h1)
      have e' : w'.1 = (ι₁ : K ⟶ K ⊗ Δ[1]).app _ y :=
        (e.trans e₁).trans (ι₁_app_zero y).symm
      let z : (W₁ : SSet.{u}) _⦋0⦌ := ⟨(ι₁ : K ⟶ K ⊗ Δ[1]).app _ y, y, rfl⟩
      have e₂ : w' = (Subcomplex.homOfLE bsq.le₃₄).app _ z := Subtype.ext e'
      have e₃ : θ.app _ w' = b.app _ y := by
        rw [e₂]
        exact congrArg (·.app _ z) hθ₁
      rw [e₃]
      exact hb y)
  refine ⟨H, ?_, ?_, hHπ⟩
  · change (Subcomplex.toRange ι₀ ≫ Subcomplex.homOfLE bsq.le₂₄) ≫
      (W₀ ⊔ W₁ : (K ⊗ Δ[1]).Subcomplex).ι ≫ H = _
    rw [hH, Category.assoc, hθ₀, ← Category.assoc, Subcomplex.toRange_ι, ι₀_fst_assoc]
  · change (Subcomplex.toRange ι₁ ≫ Subcomplex.homOfLE bsq.le₃₄) ≫
      (W₀ ⊔ W₁ : (K ⊗ Δ[1]).Subcomplex).ι ≫ H = _
    rw [hH, Category.assoc, hθ₁, ← Category.assoc, Subcomplex.toRange_ι, ι₁_fst_assoc]

/-- A transformation that is constant on `Q_n` between families with pullback squares below `n`
is a natural equivalence. -/
theorem isInvertibleEdge_of_constant_on_restriction {K : SSet.{u}}
    (a b : K ⟶ (prespectrumObjects C : SSet.{u})) (H : K ⊗ Δ[1] ⟶ (prespectrumObjects C : SSet.{u}))
    (h₀ : ι₀ ≫ H = a) (h₁ : ι₁ ≫ H = b)
    (hH : H ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C =
      fst _ _ ≫ a ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C)
    (ha : ∀ k : K _⦋0⦌, HasPullbackSquaresBelow n (homOfVertex (a.app _ k).1))
    (hb : ∀ k : K _⦋0⦌, HasPullbackSquaresBelow n (homOfVertex (b.app _ k).1)) :
    ((ihom K).obj (prespectrumObjects C : SSet.{u})).IsInvertibleEdge
      (SSet.yonedaEquiv (curry H)) := by
  have := quasicategory_prespectrumObjects (C := C)
  refine InfinityCat.isInvertibleEdge_curry_of_components H fun k ↦ ?_
  let c : (Δ[1] : SSet.{u}) ⟶ (prespectrumObjects C : SSet.{u}) :=
    lift (SSet.const k) (𝟙 Δ[1]) ≫ H
  let E : Edge (a.app _ k) (b.app _ k) := Edge.mk (SSet.yonedaEquiv c)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, const_comp,
        SSet.yonedaEquiv_const, ← h₀]
      refine congrArg (H.app _) (Eq.trans ?_ (ι₀_app_zero k).symm)
      exact Prod.ext (InfinityCat.const_app_zero (X := Δ[1]) k _) rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, const_comp,
        SSet.yonedaEquiv_const, ← h₁]
      refine congrArg (H.app _) (Eq.trans ?_ (ι₁_app_zero k).symm)
      exact Prod.ext (InfinityCat.const_app_zero (X := Δ[1]) k _) rfl)
  have hE : IsIso ((restrictBelow C n).map (hoEdge E)) := by
    rw [hoMap_hoEdge]
    refine (isInvertibleEdge_iff_isIso_homMk _).1 ⟨(Edge.InvStruct.invStructId
      (((prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C).app _ (a.app _ k))).ofEq ?_⟩
    rw [Edge.id_edge, Edge.map_edge]
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp c _)
    simp only [c, Category.assoc, hH, lift_fst_assoc, const_comp]
    exact (InfinityCat.const_app_edge _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm
  exact (isInvertibleEdge_iff_isIso_homMk E).2 (isIso_of_bijective (restrictBelow C n)
    (bijective_restrictBelow_of_hasPullbackSquaresBelow (ha k))
    (bijective_restrictBelow_of_hasPullbackSquaresBelow (hb k)) (hoEdge E))

variable (hC : SSet.HasFiniteColimits C.op)

include hC in
/-- The values of a localization have pullback squares below each level up to `n`. -/
theorem hasPullbackSquaresBelow_value (h : IsLocalizationBelow C m L) (hnm : n ≤ m)
    (X : (prespectrumObjects C : SSet.{u}) _⦋0⦌) :
    HasPullbackSquaresBelow n (homOfVertex (L.app _ X).1) :=
  (hasPullbackSquaresBelow_iff n _).2 fun i hi ↦
    isPullbackSquareOf_of_isLocalizationBelow hC h X i (hi.trans_le hnm)

include hC in
/-- **The unit.**  There is a natural transformation from the identity to `L` that is constant on
`Q_n`. -/
theorem exists_natTrans_unit (h : IsLocalizationBelow C n L) :
    ∃ H : (prespectrumObjects C : SSet.{u}) ⊗ Δ[1] ⟶ (prespectrumObjects C : SSet.{u}),
      ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = L ∧
        H ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C =
          fst _ _ ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C :=
  exists_natTrans_over_restriction (𝟙 _) L ((Category.id_comp _).trans h.2.1.symm)
    (hasPullbackSquaresBelow_value hC h le_rfl)

/-- The inclusion of `Q_m` in `Q_n`, for `n ≤ m`, is compatible with the inclusions in the
grid. -/
theorem exists_belowInclusion_eq (hnm : n ≤ m) :
    ∃ j, j ≫ belowInclusion.{u} n = belowInclusion.{u} m :=
  ⟨gridMap (f := fun p : {p : ℤ × ℤ // p.1 ≠ p.2 ∨ m ≤ p.1} ↦
    (⟨p.1, p.2.imp_right hnm.trans⟩ : {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1})) fun _ _ h ↦ h, rfl⟩

omit [Quasicategory C] in
/-- A map that changes nothing on `Q_n` changes nothing on `Q_m`, for `n ≤ m`. -/
theorem restrict_eq_of_le (hnm : n ≤ m)
    (hL : L ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C =
      (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C) :
    L ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion m)).app C =
      (prespectrumObjects C).ι ≫ (pre (belowInclusion m)).app C := by
  obtain ⟨j, hj⟩ := exists_belowInclusion_eq.{u} hnm
  rw [← hj, pre_app_comp, reassoc_of% hL]

include hC in
/-- **The sequence `L_n ⟶ L_m`.**  For `n ≤ m` there is a natural transformation from `L_n` to
`L_m` that is constant on `Q_m`. -/
theorem exists_natTrans_of_le (hnm : n ≤ m) (h : IsLocalizationBelow C n L)
    (h' : IsLocalizationBelow C m L') :
    ∃ H : (prespectrumObjects C : SSet.{u}) ⊗ Δ[1] ⟶ (prespectrumObjects C : SSet.{u}),
      ι₀ ≫ H = L ∧ ι₁ ≫ H = L' ∧
        H ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion m)).app C =
          fst _ _ ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion m)).app C := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_natTrans_over_restriction L L'
    ((restrict_eq_of_le hnm h.2.1).trans h'.2.1.symm) (hasPullbackSquaresBelow_value hC h' le_rfl)
  exact ⟨H, h₀, h₁, by rw [hH, restrict_eq_of_le hnm h.2.1]⟩

include hC in
/-- **Uniqueness.**  Two localizations below `n` are naturally equivalent. -/
theorem exists_isInvertibleEdge_natTrans (h : IsLocalizationBelow C n L)
    (h' : IsLocalizationBelow C n L') :
    ∃ H : (prespectrumObjects C : SSet.{u}) ⊗ Δ[1] ⟶ (prespectrumObjects C : SSet.{u}),
      ι₀ ≫ H = L ∧ ι₁ ≫ H = L' ∧
        ((ihom (prespectrumObjects C : SSet.{u})).obj
          (prespectrumObjects C : SSet.{u})).IsInvertibleEdge (SSet.yonedaEquiv (curry H)) := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_natTrans_over_restriction L L' (h.2.1.trans h'.2.1.symm)
    (hasPullbackSquaresBelow_value hC h' le_rfl)
  exact ⟨H, h₀, h₁, isInvertibleEdge_of_constant_on_restriction L L' H h₀ h₁ hH
    (hasPullbackSquaresBelow_value hC h le_rfl) (hasPullbackSquaresBelow_value hC h' le_rfl)⟩

include hC in
/-- For `n ≤ m` the spectra below `m` are spectra below `n`. -/
theorem essImage_le_of_le (hnm : n ≤ m) (h : IsLocalizationBelow C n L)
    (h' : IsLocalizationBelow C m L') : (hoMap L').essImage ≤ (hoMap L).essImage := fun Z hZ ↦ by
  obtain ⟨Z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Z
  exact (mem_essImage_iff_isPullbackSquareOf hC h Z).2 fun i hi ↦
    (mem_essImage_iff_isPullbackSquareOf hC h' Z).1 hZ i (hi.trans_le hnm)

include hC in
/-- **Absorption.**  For `n ≤ m` both composites of `L_n` and `L_m` are `L_m`. -/
theorem nonempty_comp_iso_of_le (hnm : n ≤ m) (h : IsLocalizationBelow C n L)
    (h' : IsLocalizationBelow C m L') :
    Nonempty (hoMap L ⋙ hoMap L' ≅ hoMap L') ∧ Nonempty (hoMap L' ⋙ hoMap L ≅ hoMap L') := by
  have := quasicategory_prespectrumObjects (C := C)
  obtain ⟨η, h₁, -, -, h₄, -⟩ := exists_reflection_of_isLocalizationBelow h
  obtain ⟨j, hj⟩ := exists_belowInclusion_eq.{u} hnm
  have hm : ∀ X, IsIso ((restrictBelow C m).map (η.app X)) := fun X ↦ by
    obtain ⟨X, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨e, he⟩ := h₁ (hoVertex X)
    change IsIso ((hoMap ((prespectrumObjects C).ι ≫ (pre (belowInclusion m)).app C)).map
      (η.app (hoVertex X)))
    rw [show (prespectrumObjects C).ι ≫ (pre (belowInclusion m)).app C =
      ((prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C) ≫ (pre j).app C by
        rw [Category.assoc, ← pre_app_comp, hj]]
    refine cast (congrArg (fun g ↦ IsIso g) (hoMap_comp_map
      ((prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C) ((pre j).app C)
      (a := X) (b := L.app _ X) (η.app (hoVertex X))).symm) ?_
    have : IsIso ((restrictBelow C n).map (η.app (hoVertex X))) := by rw [he]; infer_instance
    exact @Functor.map_isIso _ _ _ _ _ _ (hoMap ((pre j).app C)) _ this
  have hL : ∀ X, IsIso ((hoMap L').map (η.app X)) := fun X ↦
    have := hm X
    isIso_map_of_isIso_restrictBelow h' _
  have hR : ∀ X, IsIso (η.app ((hoMap L').obj X)) := fun X ↦
    (h₄ _).1 (essImage_le_of_le hC hnm h h' _ ((hoMap L').obj_mem_essImage X))
  refine ⟨⟨(NatIso.ofComponents (fun X ↦ @asIso _ _ _ _ _ (hL X)) fun f ↦ ?_).symm⟩,
    ⟨(NatIso.ofComponents (fun X ↦ @asIso _ _ _ _ _ (hR X)) fun f ↦ ?_).symm⟩⟩
  · simp only [asIso_hom, Functor.comp_map, ← Functor.map_comp]
    exact congrArg _ (η.naturality f)
  · simp only [asIso_hom, Functor.comp_map]
    exact η.naturality _

end FoundationalLemmas.SpectrificationBelow

end
