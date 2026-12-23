import Canon.Lemmas.FurtherTheory.InfinityCat.Proofs.GeneratorSquare
import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.CartesianHomotopy
import Canon.Lemmas.InfinityCat.CartesianUniversalArrow

/-!
# Equivalences between families of stable infinity-categories

Let `J` be a map between families of stable infinity-categories over `S` whose restrictions along an
edge `ε : s ⟶ t` are conservative and preserve small colimits, such as modules over varying
algebras.  If `J` keeps restrictions along `ε` and the extension of a compact generator, it is an
equivalence at `t` as soon as it is one at `s`.

## Main results

* `FurtherTheory.isEquivalence_fibreMap_of_generator`
-/

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace FurtherTheory

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

/-- A map over the base that keeps Cartesian edges commutes with the functors that they give. -/
theorem exists_square_of_cartesian [Quasicategory S] [InnerFibration q] {J : X ⟶ Y} (hJ : J ≫ q = p)
    {s t : S _⦋0⦌} {ε : Edge s t} {U : (fibre p t : SSet.{u}) ⟶ (fibre p s : SSet.{u})}
    {P : (fibre p t : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (hP : P ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm ε.edge) (hP₀ : ι₀ ≫ P = U ≫ (fibre p s).ι)
    (hP₁ : ι₁ ≫ P = (fibre p t).ι)
    (hPJ : ∀ y, SSet.IsCartesianEdge q
      (J.app _ (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ P))))
    {V : (fibre q t : SSet.{u}) ⟶ (fibre q s : SSet.{u})} {Q : (fibre q t : SSet.{u}) ⊗ Δ[1] ⟶ Y}
    (hQ : Q ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm ε.edge) (hQ₀ : ι₀ ≫ Q = V ≫ (fibre q s).ι)
    (hQ₁ : ι₁ ≫ Q = (fibre q t).ι)
    (hQc : ∀ y, SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ Q))) :
    ∃ (h : (fibre p t : SSet.{u}) ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}))
      (h₀ : ι₀ ≫ h = U ≫ fibreMap J hJ s) (h₁ : ι₁ ≫ h = fibreMap J hJ t ≫ V),
      IsInvertibleTransformation h ∧ ∀ d, ∃ B : Y _⦋2⦌,
        Y.δ 2 B = (MapEdge.component h h₀ h₁ d).edge.1 ∧
        Y.δ 0 B = SSet.yonedaEquiv (lift (SSet.const ((fibreMap J hJ t).app _ d)) (𝟙 Δ[1]) ≫ Q) ∧
        Y.δ 1 B = J.app _ (SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ P)) ∧
        q.app _ B = S.σ 0 ε.edge := by
  let K : SSet.{u} := fibre p t
  let F := fibreMap J hJ t
  have hFι : F ≫ (fibre q t).ι = (fibre p t).ι ≫ J := Subcomplex.lift_ι _ _
  have hGι : fibreMap J hJ s ≫ (fibre q s).ι = (fibre p s).ι ≫ J := Subcomplex.lift_ι _ _
  let π : K ⊗ Δ[2] ⟶ S := snd _ _ ≫ SSet.yonedaEquiv.symm (S.σ 0 ε.edge)
  have hπ : ∀ i, K ◁ stdSimplex.δ i ≫ π =
      snd _ _ ≫ SSet.yonedaEquiv.symm (S.δ i (S.σ 0 ε.edge)) := fun i => by
    rw [whiskerLeft_snd_assoc, yonedaEquiv_symm_δ]
  have hq : InnerFibration (opFunctor.map q) := SSet.JoyalHorn.innerFibration_op
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := exists_prism_of_cartesian hq (F ▷ Δ[1] ≫ Q) (P ≫ J)
    (by rw [ι₁_comp_assoc, hQ₁, hFι, ← Category.assoc, hP₁])
    (fun k => (isCartesianEdge_iff_isCoCartesianEdge_op _).1 (by
      rw [lift_whiskerRight_assoc, const_comp]
      exact hQc _)) π
    (by
      rw [hπ, Category.assoc, hQ, whiskerRight_snd_assoc]
      exact congrArg (fun z => snd _ _ ≫ SSet.yonedaEquiv.symm z) (δ_comp_σ_self_apply 0 _))
    (by
      rw [hπ, Category.assoc, hJ, hP]
      exact congrArg (fun z => snd _ _ ≫ SSet.yonedaEquiv.symm z) (δ_comp_σ_succ_apply 0 _))
  have hg : (K ◁ stdSimplex.δ 2 ≫ σ) ≫ q = SSet.const s := by
    rw [Category.assoc, hσ, hπ, show S.δ 2 (S.σ 0 ε.edge) = S.σ 0 s from
      (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
        (congrArg (S.σ 0) ε.src_eq), show SSet.yonedaEquiv.symm (S.σ 0 s) = SSet.const s from
        (Equiv.symm_apply_eq _).2
          (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => S.map r.op s) (Subsingleton.elim _ _)), comp_const]
  let h : K ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}) := Subcomplex.lift _ (range_le_fibre q s _ hg)
  have hι : h ≫ (fibre q s).ι = K ◁ stdSimplex.δ 2 ≫ σ := Subcomplex.lift_ι _ _
  have h₀ : ι₀ ≫ h = U ≫ fibreMap J hJ s := by
    rw [← cancel_mono (fibre q s).ι, Category.assoc, hι, Category.assoc, hGι, ← Category.assoc U,
      ← hP₀, Category.assoc, ← hσ₁, ← Category.assoc, ι₀_whiskerLeft_δ_two, Category.assoc]
  have h₁ : ι₁ ≫ h = F ≫ V := by
    rw [← cancel_mono (fibre q s).ι, Category.assoc, hι, Category.assoc, ← hQ₀,
      ← ι₀_comp_assoc, ← hσ₀, ← Category.assoc, ← ι₀_whiskerLeft_δ_zero, Category.assoc]
  have hB : ∀ (d : K _⦋0⦌) (i : Fin 3),
      Y.δ i (SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[2]) ≫ σ)) =
        SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) := fun d i => by
    rw [reassoc_of% (lift_const_comp_whiskerLeft_δ d i), stdSimplex.yonedaEquiv_δ_comp]
  have hB₀ (d : K _⦋0⦌) : Y.δ 0 (SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[2]) ≫ σ)) =
      SSet.yonedaEquiv (lift (SSet.const (F.app _ d)) (𝟙 Δ[1]) ≫ Q) := by
    rw [hB, hσ₀, lift_whiskerRight_assoc, const_comp]
  have hB₁ (d : K _⦋0⦌) : Y.δ 1 (SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[2]) ≫ σ)) =
      J.app _ (SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ P)) := by
    rw [hB, hσ₁, ← Category.assoc, SSet.yonedaEquiv_comp]
  have hB₂ (d : K _⦋0⦌) : Y.δ 2 (SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[2]) ≫ σ)) =
      (MapEdge.component h h₀ h₁ d).edge.1 := by
    rw [hB, ← hι, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  have hBq (d : K _⦋0⦌) : q.app _ (SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[2]) ≫ σ)) =
      S.σ 0 ε.edge := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hσ, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
  refine ⟨h, h₀, h₁, fun d => ?_, fun d => ⟨_, hB₂ d, hB₀ d, hB₁ d, hBq d⟩⟩
  have hc := IsCartesianEdge.first_of_triangle ‹_› _ ((hB₀ d).symm ▸ hQc _)
    ((hB₁ d).symm ▸ hPJ d)
  rw [hB₂ d] at hc
  let e := MapEdge.component h h₀ h₁ d
  have he := app_edge_of_fibre e.edge
  obtain ⟨e', he', hi⟩ := exists_invertible_fibre_edge
    (IsCartesianEdge.isInvertibleEdge_of_degenerate ‹_› (e.map (fibre q s).ι) hc he) he
  obtain rfl : e' = e.edge := Subtype.ext he'
  exact hi

/-- **Equivalences of fibres along an edge.**  A map `J` over the base is an equivalence at the end
of an edge if it is one at the start and keeps Cartesian edges and one coCartesian edge, out of a
compact generator. -/
theorem isEquivalence_fibreMap_of_generator [UnivLE.{w, u}] [Small.{w} (ULift.{u} ℕ)]
    [Quasicategory S] [InnerFibration p] [InnerFibration q] {J : X ⟶ Y} (hJ : J ≫ q = p)
    {s t : S _⦋0⦌} {ε : Edge s t} (hXs : IsStableCategory (fibre p s : SSet.{u}))
    (hXt : IsStableCategory (fibre p t : SSet.{u})) (hYt : IsStableCategory (fibre q t : SSet.{u}))
    (hXsc : SSet.IsCocomplete.{w} (fibre p s : SSet.{u}))
    (hXtc : SSet.IsCocomplete.{w} (fibre p t : SSet.{u}))
    (hYtc : SSet.IsCocomplete.{w} (fibre q t : SSet.{u}))
    [LocallySmall.{w} (hoFunctor.obj (fibre p s : SSet.{u}))]
    {U : (fibre p t : SSet.{u}) ⟶ (fibre p s : SSet.{u})} (hU : SSet.PreservesSmallColimits.{w} U)
    (hUr : IsConservative U) {P : (fibre p t : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (hP : P ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm ε.edge) (hP₀ : ι₀ ≫ P = U ≫ (fibre p s).ι)
    (hP₁ : ι₁ ≫ P = (fibre p t).ι)
    (hPc : ∀ y, SSet.IsCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ P)))
    {V : (fibre q t : SSet.{u}) ⟶ (fibre q s : SSet.{u})} (hV : SSet.PreservesSmallColimits.{w} V)
    (hVr : IsConservative V) {Q : (fibre q t : SSet.{u}) ⊗ Δ[1] ⟶ Y}
    (hQ : Q ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm ε.edge) (hQ₀ : ι₀ ≫ Q = V ≫ (fibre q s).ι)
    (hQ₁ : ι₁ ≫ Q = (fibre q t).ι)
    (hQc : ∀ y, SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ Q)))
    (hJc : ∀ e, p.app _ e = ε.edge → SSet.IsCartesianEdge p e → SSet.IsCartesianEdge q (J.app _ e))
    (hs : InfinityCat.IsEquivalence (fibreMap J hJ s)) {x : (fibre p s : SSet.{u}) _⦋0⦌}
    (hx : IsCompactGenerator.{w} x) {c : X _⦋1⦌} (hcx : X.δ 1 c = x.1) (hcε : p.app _ c = ε.edge)
    (hc : IsCoCartesianEdge p c) (hcJ : IsCoCartesianEdge q (J.app _ c)) :
    InfinityCat.IsEquivalence (fibreMap J hJ t) := by
  have := quasicategory_fibre q s
  let d : (fibre p t : SSet.{u}) _⦋0⦌ := ⟨X.δ 0 c, (vertex_mem_fibre_iff p t _).2 (by
    rw [δ_naturality_apply, hcε, ε.tgt_eq])⟩
  have hp (y) : p.app _ (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ P)) = ε.edge := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hP, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
  let b := MapEdge.component P hP₀ hP₁ d
  obtain ⟨A, hA₀, hA₁, hA⟩ := InfinityCat.IsCartesianEdge.exists_two_simplex (hPc d) c b.tgt_eq.symm
    (S.σ 0 ε.edge) ((δ_comp_σ_self_apply 0 _).trans (hp d).symm)
    ((δ_comp_σ_succ_apply 0 _).trans hcε.symm)
  obtain ⟨e, he⟩ := exists_fibre_edge_of_app_eq (p := p) (t := s) (x := x) (y := U.app _ d)
    (X.δ 2 A)
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl A).trans
      ((congrArg (X.δ 1) hA₁).trans hcx))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) A).trans
      ((congrArg (X.δ 1) hA₀).trans b.src_eq))
    ((δ_naturality_apply p 2 A).trans ((congrArg (S.δ 2) hA).trans
      ((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
        (congrArg (S.σ 0) ε.src_eq))))
  have hu := isUniversalArrowTo_of_isCoCartesianEdge hP hP₀ hP₁ he.symm hA₀ hA hPc (hA₁.symm ▸ hc)
  obtain ⟨h, h₀, h₁, hh, hB⟩ := exists_square_of_cartesian hJ hP hP₀ hP₁
    (fun y => hJc _ (hp y) (hPc y)) hQ hQ₀ hQ₁ hQc
  obtain ⟨B, hB₂, hB₀, hB₁, hBq⟩ := hB d
  obtain ⟨e', ⟨k⟩⟩ := exists_compStruct (e.map (fibreMap J hJ s)) (MapEdge.component h h₀ h₁ d)
  obtain ⟨r₀, r₁, r₂, r₃⟩ := faces_tripled ε.edge
  obtain ⟨C, hC₂, hC₀, hC₁, hC⟩ := exists_face_one (p := q)
    (hB₂.trans (congrArg Subtype.val k.d₀).symm) _ (r₀.trans hBq.symm)
    (r₃.trans ((congrArg (fun z => S.σ 0 (S.σ 0 z)) ε.src_eq).trans
      (app_two_simplex_of_fibre k.simplex).2.symm))
    (hB₁.trans ((congrArg (J.app _) hA₀).symm.trans (δ_naturality_apply J 0 A)))
    ((δ_naturality_apply J 2 A).symm.trans
      ((congrArg (J.app _) he).symm.trans (congrArg Subtype.val k.d₂).symm))
    (r₂.trans (hA.symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hJ _) A).symm))
  have hu' := isUniversalArrowTo_of_isCoCartesianEdge hQ hQ₀ hQ₁
    (hC₂.trans (congrArg Subtype.val k.d₁)) (hC₀.trans hB₀) (hC.trans r₁) hQc
    (by rwa [hC₁, ← δ_naturality_apply, hA₁])
  exact isEquivalence_of_generator_square hXs hXt hYt hXsc hXtc hYtc hU hUr hV hVr hs h₀ h₁ hh hx hu
    hu' ⟨k⟩

end FurtherTheory
