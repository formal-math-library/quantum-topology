import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.BarRealization.SubcategoryCocones
import Canon.Lemmas.InfinityCat.ColimitSkeleta.LeftFibrationSlices
import Canon.Lemmas.InfinityCat.EdgeSubcomplexQuasicategory
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseInitial
import Canon.Lemmas.InfinityCat.LocalFibrewise

/-!
# Colimits in a subcategory

Let `P` be a class of edges of an infinity-category that is closed under composition and homotopy.
A cocone with apex `L` in the subcategory of `P` is a colimit there exactly when composition with it
is an equivalence, for every object `T` of the subcategory, from the maps `L ⟶ T` in `P` to the
cocones with apex `T` whose legs lie in `P`.  Composition may be given by any map between the slices
that carries the identity of `L` to the cocone.

## Main definitions and results

* `InfinityCat.BarRealization.fibreLegsIn`: the cocones with a given apex and legs in a class.
* `InfinityCat.BarRealization.isColimitCocone_edgeSubcomplex_iff`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits

namespace InfinityCat.BarRealization

variable {X K N : SSet.{u}} {P : Set (X _⦋1⦌)}

/-- A map over the base from the cocones under `a` to the cocones under `p` keeps the class of
cocones with legs in `P`, if it does so for one cocone `s₀` with a constant leg, at every cocone to
which there is a morphism from `s₀`. -/
theorem app_mem_legsIn (hP : ∀ t : X _⦋2⦌, X.δ 2 t ∈ P → X.δ 0 t ∈ P → X.δ 1 t ∈ P)
    (hP' : ∀ (t : X _⦋2⦌) (x : X _⦋0⦌), X.δ 2 t = X.σ 0 x → X.δ 1 t ∈ P → X.δ 0 t ∈ P)
    {a : N ⟶ X} {p : K ⟶ X} {Φ : altSlice a ⟶ altSlice p}
    (w : Φ ≫ altSlice.forget p = altSlice.forget a) {s₀ s : (altSlice a) _⦋0⦌} (e : Edge s₀ s)
    {n : N _⦋0⦌} {x : X _⦋0⦌} (hn : X.σ 0 (a.app _ n) ∈ P) (h₀ : altSlice.legEdge s₀ n = X.σ 0 x)
    (hs₀ : Φ.app _ s₀ ∈ legsIn p P) (hs : altSlice.legEdge s n ∈ P) :
    Φ.app _ s ∈ legsIn p P := fun k => by
  obtain ⟨t, t', h₁, h₂, h₃, h₄, h₅⟩ := exists_triangles e n
  have he : (altSlice.forget a).app _ e.edge ∈ P :=
    h₄ ▸ hP' t' x (h₃.trans h₀) (h₅ ▸ hP t (h₁ ▸ hn) (h₂ ▸ hs))
  obtain ⟨r, r', g₁, g₂, g₃, g₄, g₅⟩ := exists_triangles (e.map Φ) k
  have hw : (altSlice.forget p).app _ (e.map Φ).edge = (altSlice.forget a).app _ e.edge :=
    congrArg (fun φ : altSlice a ⟶ X => φ.app _ e.edge) w
  exact g₂ ▸ hP' r _ g₁ (g₅ ▸ hP r' (g₃ ▸ hs₀ k) (g₄.trans hw ▸ he))

/-- A monomorphism with values in a full part through which the inclusion of this part factors is an
isomorphism onto it. -/
theorem exists_iso_fullSubcomplex {A B : SSet.{u}} (R : A ⟶ B) [Mono R] {S : Set (B _⦋0⦌)}
    (hR : ∀ a, R.app _ a ∈ S) (f : (fullSubcomplex B S : SSet.{u}) ⟶ A)
    (hf : f ≫ R = (fullSubcomplex B S).ι) :
    ∃ e : A ≅ (fullSubcomplex B S : SSet.{u}), e.hom ≫ (fullSubcomplex B S).ι = R := by
  have h := range_le_fullSubcomplex R hR
  refine ⟨⟨Subcomplex.lift R h, f, ?_, ?_⟩, Subcomplex.lift_ι R h⟩
  · rw [← cancel_mono R, Category.assoc, hf, Subcomplex.lift_ι, Category.id_comp]
  · rw [← cancel_mono (fullSubcomplex B S).ι, Category.assoc, Subcomplex.lift_ι, hf,
      Category.id_comp]

/-- The cocones with apex `t` whose legs lie in a class of edges. -/
def fibreLegsIn (p : K ⟶ X) (t : (Δ[0] : SSet.{u}) ⟶ X) (P : Set (X _⦋1⦌)) :
    Set ((pullback (altSlice.forget p) t) _⦋0⦌) :=
  {s | (pullback.fst (altSlice.forget p) t).app _ s ∈ legsIn p P}

/-- Cocones with a fixed apex that are joined by a morphism have legs in `P` together. -/
theorem mem_fibreLegsIn_of_edge (hP : ∀ t : X _⦋2⦌, X.δ 2 t ∈ P → X.δ 0 t ∈ P → X.δ 1 t ∈ P)
    (hP' : ∀ (t : X _⦋2⦌) (x : X _⦋0⦌), X.δ 2 t = X.σ 0 x → X.δ 1 t ∈ P → X.δ 0 t ∈ P)
    {p : K ⟶ X} {t : (Δ[0] : SSet.{u}) ⟶ X}
    (ht : X.σ 0 (t.app _ (stdSimplex.obj₀Equiv.symm 0)) ∈ P)
    {s s' : (pullback (altSlice.forget p) t) _⦋0⦌} (e : Edge s s') (hs : s ∈ fibreLegsIn p t P) :
    s' ∈ fibreLegsIn p t P := fun k => by
  obtain ⟨r, r', h₁, h₂, h₃, h₄, h₅⟩ := exists_triangles (e.map (pullback.fst _ _)) k
  have he : (altSlice.forget p).app _ (e.map (pullback.fst _ _)).edge =
      X.σ 0 (t.app _ (stdSimplex.obj₀Equiv.symm 0)) :=
    (congrArg (fun φ : pullback (altSlice.forget p) t ⟶ X => φ.app _ e.edge)
      pullback.condition).trans ((congrArg (t.app _)
        (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))).trans
          (σ_naturality_apply t 0 _))
  exact h₂ ▸ hP' r _ h₁ (h₅ ▸ hP r' (h₃ ▸ hs k) (h₄.trans he ▸ ht))

section Fibre

variable {q : K ⟶ (edgeSubcomplex X P : SSet.{u})} {p : K ⟶ X}
  {t : (Δ[0] : SSet.{u}) ⟶ (edgeSubcomplex X P : SSet.{u})} {t' : (Δ[0] : SSet.{u}) ⟶ X}

/-- The cocones with apex `t` in a subcategory, as cocones. -/
noncomputable def fibreInclusion (hq : q ≫ (edgeSubcomplex X P).ι = p)
    (ht : t ≫ (edgeSubcomplex X P).ι = t') :
    pullback (altSlice.forget q) t ⟶ pullback (altSlice.forget p) t' :=
  pullback.map _ _ _ _ (altSlice.postcomp (edgeSubcomplex X P).ι hq) (𝟙 _) (edgeSubcomplex X P).ι
    (altSlice.postcomp_forget _ _).symm (by rw [ht, Category.id_comp])

@[reassoc]
theorem fibreInclusion_fst (hq : q ≫ (edgeSubcomplex X P).ι = p)
    (ht : t ≫ (edgeSubcomplex X P).ι = t') : fibreInclusion hq ht ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ altSlice.postcomp (edgeSubcomplex X P).ι hq :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem fibreInclusion_snd (hq : q ≫ (edgeSubcomplex X P).ι = p)
    (ht : t ≫ (edgeSubcomplex X P).ι = t') :
    fibreInclusion hq ht ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The cocones with apex `t` in a subcategory are the cocones with apex `t` whose legs lie in its
class of edges. -/
theorem exists_fibre_iso (hP : ∀ t : X _⦋2⦌, X.δ 2 t ∈ P → X.δ 0 t ∈ P → X.δ 1 t ∈ P)
    (hq : q ≫ (edgeSubcomplex X P).ι = p) (ht : t ≫ (edgeSubcomplex X P).ι = t') :
    ∃ e : pullback (altSlice.forget q) t ≅
        (fullSubcomplex (pullback (altSlice.forget p) t') (fibreLegsIn p t' P) : SSet.{u}),
      e.hom ≫ (fullSubcomplex _ _).ι = fibreInclusion hq ht := by
  have h₁ := fibreInclusion_fst hq ht
  have h₂ := fibreInclusion_snd hq ht
  have : Mono (fibreInclusion hq ht) := ⟨fun a b h => pullback.hom_ext
    ((cancel_mono (altSlice.postcomp (edgeSubcomplex X P).ι hq)).1 (by
      rw [Category.assoc, Category.assoc, ← h₁, reassoc_of% h]))
    (by rw [← h₂, reassoc_of% h])⟩
  obtain ⟨f, hf, hf'⟩ := exists_comp_postcomp_eq hP hq
    ((fullSubcomplex _ (fibreLegsIn p t' P)).ι ≫ pullback.fst _ _)
    ((fullSubcomplex _ (fibreLegsIn p t' P)).ι ≫ pullback.snd _ _ ≫ t)
    (by rw [Category.assoc, pullback.condition, Category.assoc, Category.assoc, ht])
    (fun z => (vertex_mem_fullSubcomplex_iff (P := fibreLegsIn p t' P) _).1 z.2)
  refine exists_iso_fullSubcomplex _ (fun a => ?_)
    (pullback.lift f ((fullSubcomplex _ (fibreLegsIn p t' P)).ι ≫ pullback.snd _ _)
      (by rw [hf', Category.assoc])) (pullback.hom_ext ?_ ?_)
  · have h := congrArg (fun φ : _ ⟶ altSlice p => φ.app _ a) h₁
    exact Set.mem_of_eq_of_mem (s := legsIn p P) h (postcomp_mem_legsIn hq _)
  · rw [Category.assoc, h₁, pullback.lift_fst_assoc, hf]
  · rw [Category.assoc, h₂, pullback.lift_snd]

end Fibre

/-- A map between full parts is an equivalence as soon as it is one in other descriptions of the
parts, and conversely. -/
theorem isEquivalenceBetween_iff_of_iso {A A' B B' : SSet.{u}} [Quasicategory A] [Quasicategory A']
    {F : B ⟶ B'} {S : Set (B _⦋0⦌)} {S' : Set (B' _⦋0⦌)} (F' : A ⟶ A')
    (e : A ≅ (fullSubcomplex B S : SSet.{u})) (e' : A' ≅ (fullSubcomplex B' S' : SSet.{u}))
    (h : F' ≫ e'.hom ≫ (fullSubcomplex B' S').ι = e.hom ≫ (fullSubcomplex B S).ι ≫ F) :
    IsEquivalenceBetween F S S' ↔ IsEquivalence F' := by
  have := quasicategory_of_iso e
  have := quasicategory_of_iso e'
  constructor
  · rintro ⟨G, hG, hG'⟩
    have hF : F' = e.hom ≫ G ≫ e'.inv := by
      rw [← cancel_mono e'.hom, ← cancel_mono (fullSubcomplex B' S').ι]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [h, hG]
    exact hF ▸ (isEquivalence_of_isIso e.hom).comp (hG'.comp (isEquivalence_of_isIso e'.inv))
  · intro hF
    refine ⟨e.inv ≫ F' ≫ e'.hom, ?_, (isEquivalence_of_isIso e.inv).comp
      (hF.comp (isEquivalence_of_isIso e'.hom))⟩
    rw [Category.assoc, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The fibres of a left fibration are Kan complexes. -/
theorem kanComplex_pullback_of_leftFibrations {A T : SSet.{u}} {p : A ⟶ T} (hp : leftFibrations p)
    (t : (Δ[0] : SSet.{u}) ⟶ T) : KanComplex (pullback p t) := by
  have : KanComplex (Δ[0] : SSet.{u}) := HigherCat.kanComplex_stdSimplex_zero
  have h : leftFibrations (pullback.snd p t) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback p t) hp
  have := h.fibration_of_kanComplex
  exact CobordismProgram.kanComplex_of_fibration (pullback.snd p t)


/-- **Colimits in a subcategory.** Let `P` be a class of edges of an infinity-category closed under
composition and homotopy, and `Φ` a map over it from the slice under an object `L` to the cocones
under a diagram. If `Φ` carries the identity to a cocone `c` of the subcategory of `P`, then `c` is
a colimit there exactly when `Φ` restricts, over every object `T` of the subcategory, to an
equivalence from the maps `L ⟶ T` in `P` to the cocones with apex `T` and legs in `P`. -/
theorem isColimitCocone_edgeSubcomplex_iff [Quasicategory X]
    (hP : ∀ t : X _⦋2⦌, X.δ 2 t ∈ P → X.δ 0 t ∈ P → X.δ 1 t ∈ P)
    (hP' : ∀ (t : X _⦋2⦌) (x : X _⦋0⦌), X.δ 2 t = X.σ 0 x → X.δ 1 t ∈ P → X.δ 0 t ∈ P)
    {q : K ⟶ (edgeSubcomplex X P : SSet.{u})} {p : K ⟶ X} (hq : q ≫ (edgeSubcomplex X P).ι = p)
    (L : (edgeSubcomplex X P : SSet.{u}) _⦋0⦌)
    (Φ : altSlice (SSet.const L.1 : (Δ[0] : SSet.{u}) ⟶ X) ⟶ altSlice p)
    (w : Φ ≫ altSlice.forget p = altSlice.forget _)
    (c : K ⊗ Δ[1] ⟶ (edgeSubcomplex X P : SSet.{u})) (h₀ : ι₀ ≫ c = q)
    (h₁ : ι₁ ≫ c = SSet.const L) (h₀' : ι₀ ≫ c ≫ (edgeSubcomplex X P).ι = p)
    (h₁' : ι₁ ≫ c ≫ (edgeSubcomplex X P).ι = SSet.const L.1)
    (hc : Φ.app _ (altSlice.coconeVertexOf (SSet.const L.1) L.1 (comp_const _ _) (comp_const _ _)) =
      altSlice.coconeVertexOf (c ≫ (edgeSubcomplex X P).ι) L.1 h₀' h₁') :
    IsColimitCocone c L ↔ ∀ T : (edgeSubcomplex X P : SSet.{u}) _⦋0⦌,
      IsEquivalenceBetween (leftFibrations.onFibre Φ w (SSet.const T.1))
        (fibreLegsIn _ _ P) (fibreLegsIn p _ P) := by
  have : Quasicategory (edgeSubcomplex X P : SSet.{u}) := quasicategory_edgeSubcomplex P hP
  let D := (edgeSubcomplex X P : SSet.{u})
  let ι : D ⟶ X := (edgeSubcomplex X P).ι
  let i₀ := altSlice.coconeVertexOf (p := (SSet.const L.1 : (Δ[0] : SSet.{u}) ⟶ X))
    (SSet.const L.1) L.1 (comp_const _ _) (comp_const _ _)
  have hi₀ : IsStronglyInitial i₀ := HomInitial.isStronglyInitial_identity L.1
  let a : (Δ[0] : SSet.{u}) ⟶ D := SSet.const L
  have ha : a ≫ ι = SSet.const L.1 := const_comp L ι
  let j₀ := altSlice.coconeVertexOf (p := a) (SSet.const L) L (comp_const _ _) (comp_const _ _)
  have hj₀ : IsStronglyInitial j₀ := HomInitial.isStronglyInitial_identity L
  have hLP : X.σ 0 L.1 ∈ P := edge_mem_of_mem_edgeSubcomplex (D.σ 0 L).2
  -- the restriction of the map to the subcategory
  obtain ⟨Φ', hΦ, w'⟩ := exists_comp_postcomp_eq hP hq (altSlice.postcomp ι ha ≫ Φ)
    (altSlice.forget a) (by rw [Category.assoc, w, altSlice.postcomp_forget]) (fun z => by
      obtain ⟨e⟩ := hi₀.nonempty_edge ((altSlice.postcomp ι ha).app _ z)
      refine app_mem_legsIn hP hP' w e (n := stdSimplex.obj₀Equiv.symm 0) (x := L.1)
        ((const_app_zero (X := Δ[0]) L.1 _).symm ▸ hLP)
        (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => X.map φ.op L.1)
          (SimplexCategory.isTerminalZero.hom_ext _ _))
        (hc ▸ fun k => ?_) (postcomp_mem_legsIn ha z _)
      exact edge_mem_of_mem_edgeSubcomplex (c.app _ _).2)
  replace w' : Φ' ≫ altSlice.forget q = altSlice.forget a := w'
  have hj : (altSlice.postcomp ι ha).app _ j₀ = i₀ := altSlice.obj_ext
    ((Category.assoc _ _ _).trans (congrArg _ (const_comp L ι))) (const_comp L ι)
  have hcj : Φ'.app _ j₀ = altSlice.coconeVertexOf c L h₀ h₁ := by
    have hinj := (mono_iff_injective _).1
      ((NatTrans.mono_iff_mono_app (altSlice.postcomp ι hq)).1 (mono_postcomp_ι hq) (op ⦋0⦌))
    refine hinj ((congrArg (fun φ : altSlice a ⟶ altSlice p => φ.app _ j₀) hΦ).trans ?_)
    refine (congrArg (Φ.app _) hj).trans (hc.trans ?_)
    exact (altSlice.obj_ext (Category.assoc _ _ _) (const_comp L ι)).symm
  -- the fibres
  have hfib : ∀ T : D _⦋0⦌, IsEquivalenceBetween (leftFibrations.onFibre Φ w (SSet.const T.1))
      (fibreLegsIn _ _ P) (fibreLegsIn p _ P) ↔
        HigherCat.IsWeakEquivalence (leftFibrations.onFibre Φ' w' (SSet.const T)) := fun T => by
    have hT : (SSet.const T : (Δ[0] : SSet.{u}) ⟶ D) ≫ ι = SSet.const T.1 := const_comp T ι
    obtain ⟨e, he⟩ := exists_fibre_iso hP ha hT
    obtain ⟨e', he'⟩ := exists_fibre_iso hP hq hT
    have := kanComplex_pullback_of_leftFibrations (altSlice.leftFibrations_forget a) (SSet.const T)
    have := kanComplex_pullback_of_leftFibrations (altSlice.leftFibrations_forget q) (SSet.const T)
    rw [← isEquivalence_iff_isWeakEquivalence]
    refine isEquivalenceBetween_iff_of_iso _ e e' ?_
    rw [he', reassoc_of% he]
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, fibreInclusion_fst, fibreInclusion_fst_assoc,
        leftFibrations.onFibre_fst, leftFibrations.onFibre_fst_assoc]
      rw [hΦ]
    · simp only [Category.assoc, fibreInclusion_snd, leftFibrations.onFibre_snd]
  rw [isColimitCocone_iff_isStronglyInitial_coconeVertexOf c L h₀ h₁, ← hcj]
  constructor
  · intro h T
    rw [hfib]
    have hG := leftFibrations.isWeakEquivalence_fibre_of_isStronglyInitial
      (altSlice.leftFibrations_forget a) (altSlice.leftFibrations_forget q) Φ' w' (𝟙 D)
      (x := (inv (pullback.fst (altSlice.forget a) (𝟙 D))).app _ j₀)
      ((isStronglyInitial_app_iff_of_isIso _ _).2 hj₀)
      ((isStronglyInitial_app_iff_of_isIso (pullback.fst (altSlice.forget q) (𝟙 D)) _).1
        (Eq.mpr (congrArg IsStronglyInitial ?_) h)) (SSet.const T)
    · have key : ∀ s : (Δ[0] : SSet.{u}) ⟶ D, s = SSet.const T →
          HigherCat.IsWeakEquivalence (leftFibrations.onFibre Φ' w' s) →
            HigherCat.IsWeakEquivalence (leftFibrations.onFibre Φ' w' (SSet.const T)) := by
        rintro _ rfl h
        exact h
      exact key _ (Category.comp_id _) hG
    · refine (congrArg (fun φ : _ ⟶ altSlice q => φ.app _
        ((inv (pullback.fst (altSlice.forget a) (𝟙 D))).app _ j₀)) (pullback.lift_fst _ _ _)).trans
          (congrArg (Φ'.app _) ?_)
      exact congrArg (fun φ : altSlice a ⟶ altSlice a => φ.app _ j₀)
        (IsIso.inv_hom_id (pullback.fst (altSlice.forget a) (𝟙 D)))
  · intro h
    exact (leftFibrations.isStronglyInitial_app_iff (altSlice.leftFibrations_forget a)
      (altSlice.leftFibrations_forget q) Φ' w' (fun s => by
        obtain ⟨T, rfl⟩ : ∃ T : D _⦋0⦌, SSet.const T = s :=
          ⟨SSet.yonedaEquiv s, SSet.yonedaEquiv.injective (yonedaEquiv_const _)⟩
        exact (hfib T).1 (h T)) j₀).2 hj₀

end InfinityCat.BarRealization
