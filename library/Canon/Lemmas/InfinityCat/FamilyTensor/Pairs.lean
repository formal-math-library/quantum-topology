import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.LinearTransform.Spans
import Canon.Lemmas.InfinityCat.FamilyTensor.PointSections
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Pairing objects of a family over the parameters

Let `q : X ⟶ S × N(Fin_*)` be a coCartesian family of symmetric monoidal infinity-categories and
`f : P ⟶ S`.  The two projections of the objects over `{*, 1, 2}` to pairs of objects over
`{*, 1}` form a map of coCartesian fibrations over `P` which is an equivalence on each fibre by
the Segal condition.  So two families of objects over `{*, 1}` with the same parameters are the
projections of a family over `{*, 1, 2}`, up to invertible transformations over the parameters,
and this family moves along coCartesian edges where both of them do.

## Main results

* `InfinityCat.isIsofibration_of_isCoCartesianFibration`
* `InfinityCat.familyOver.isEquivalence_toPairs`: the relative Segal equivalence.
* `InfinityCat.familyOver.exists_pairing`: the pairing.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

/-- A coCartesian fibration over a quasicategory is an isofibration. -/
theorem isIsofibration_of_isCoCartesianFibration {E B : SSet.{u}} [Quasicategory B] {p : E ⟶ B}
    (hp : IsCoCartesianFibration p) : IsIsofibration p := by
  have := hp.1
  refine ⟨quasicategory_of_innerFibration p, inferInstance, hp.1, fun x y g ⟨I⟩ => ?_⟩
  obtain ⟨e, he₁, he₂, he₃⟩ := hp.2 x g.edge g.src_eq
  let d : Edge x (E.δ 0 e) := Edge.mk e he₁ rfl
  have : Quasicategory E := quasicategory_of_innerFibration p
  obtain ⟨J⟩ := IsCoCartesianEdge.isInvertibleEdge_of_base hp.1 d he₃ (he₂.symm ▸ ⟨I.ofEq rfl⟩)
  exact ⟨_, d, ⟨J.ofEq rfl⟩, he₂⟩

/-- An equivalence over the base that preserves coCartesian edges reflects them. -/
theorem IsEquivalence.isCoCartesianEdge_of_map {M N B : SSet.{u}} [Quasicategory B] {r : M ⟶ B}
    {s : N ⟶ B} {F : M ⟶ N} (hF : IsEquivalence F) (hFs : F ≫ s = r)
    (hr : IsCoCartesianFibration r) (hs : IsCoCartesianFibration s)
    (hFc : ∀ e, IsCoCartesianEdge r e → IsCoCartesianEdge s (F.app _ e)) (e : M _⦋1⦌)
    (he : IsCoCartesianEdge s (F.app _ e)) : IsCoCartesianEdge r e := by
  have := hr.1
  have := hs.1
  have : Quasicategory M := quasicategory_of_innerFibration r
  have : Quasicategory N := quasicategory_of_innerFibration s
  obtain ⟨e', he'₁, he'p, he'⟩ := hr.2 (M.δ 1 e) (r.app _ e) (δ_naturality_apply r 1 _).symm
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := he'.exists_two_simplex e he'₁.symm (B.σ 1 (r.app _ e))
    ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans he'p.symm) (δ_comp_σ_self_apply (1 : Fin 2) _)
  let t : Edge (M.δ 1 (M.δ 0 σ)) (M.δ 0 (M.δ 0 σ)) := Edge.mk' (M.δ 0 σ)
  have hFt : IsCoCartesianEdge s (F.app _ (M.δ 0 σ)) := by
    rw [δ_naturality_apply]
    exact IsCoCartesianEdge.second_of_triangle hs.1 _
      (by rw [← δ_naturality_apply, hσ₂]; exact hFc e' he')
      (by rw [← δ_naturality_apply, hσ₁]; exact he)
  have hbase : s.app _ (F.app _ (M.δ 0 σ)) = B.σ 0 (B.δ 0 (r.app _ e)) := by
    rw [← NatTrans.comp_app_apply, hFs, δ_naturality_apply, hσ]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
  obtain ⟨I⟩ := hFt.invStruct_of_degenerate hbase
  have ht : IsInvertibleEdge t :=
    hF.isInvertibleEdge_of_map t ((isInvertibleEdge_iff_edge _).2 ⟨I.ofEq rfl⟩)
  rw [← hσ₁]
  exact IsCoCartesianEdge.long_of_triangle hr.1 σ (by rw [hσ₂]; exact he')
    (isCoCartesianEdge_of_isInvertibleEdge hr.1 t ((isInvertibleEdge_iff_edge _).1 ht))

namespace familyOver

variable {X S P L : SSet.{u}} (q : X ⟶ S ⊗ NFin.{u}) (f : P ⟶ S)

/-- Pairs of objects over `{*, 1}` with the same parameter. -/
abbrev pairs : SSet.{u} :=
  pullback (proj q f (NFin.pt 1) ⊗ₘ proj q f (NFin.pt 1))
    (CartesianMonoidalCategory.lift (𝟙 P) (𝟙 P))

/-- The parameter of a pair. -/
def pairsProj : pairs q f ⟶ P :=
  pullback.snd _ _

/-- The first member of a pair. -/
def pairsFst : pairs q f ⟶ familyOver q f (NFin.pt 1) :=
  pullback.fst _ _ ≫ fst _ _

/-- The second member of a pair. -/
def pairsSnd : pairs q f ⟶ familyOver q f (NFin.pt 1) :=
  pullback.fst _ _ ≫ snd _ _

/-- The first member lies over the parameter. -/
@[reassoc]
theorem pairsFst_proj : pairsFst q f ≫ proj q f (NFin.pt 1) = pairsProj q f := by
  have h := (pullback.condition (f := proj q f (NFin.pt 1) ⊗ₘ proj q f (NFin.pt 1))
    (g := CartesianMonoidalCategory.lift (𝟙 P) (𝟙 P))) =≫ fst _ _
  simpa [pairsFst, pairsProj] using h

/-- The second member lies over the parameter. -/
@[reassoc]
theorem pairsSnd_proj : pairsSnd q f ≫ proj q f (NFin.pt 1) = pairsProj q f := by
  have h := (pullback.condition (f := proj q f (NFin.pt 1) ⊗ₘ proj q f (NFin.pt 1))
    (g := CartesianMonoidalCategory.lift (𝟙 P) (𝟙 P))) =≫ snd _ _
  simpa [pairsSnd, pairsProj] using h

variable {q f}

/-- Families of pairs are determined by their members. -/
theorem pairs_hom_ext {a b : L ⟶ pairs q f} (h₀ : a ≫ pairsFst q f = b ≫ pairsFst q f)
    (h₁ : a ≫ pairsSnd q f = b ≫ pairsSnd q f) : a = b := by
  refine pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
  · simpa [pairsFst] using h₀
  · simpa [pairsSnd] using h₁
  · have := congrArg (· ≫ proj q f (NFin.pt 1)) h₀
    simpa [pairsFst_proj, pairsProj] using this

/-- Two families of objects with the same parameters form a family of pairs. -/
theorem exists_pair {a b : L ⟶ familyOver q f (NFin.pt 1)} {x : L ⟶ P}
    (ha : a ≫ proj q f (NFin.pt 1) = x) (hb : b ≫ proj q f (NFin.pt 1) = x) :
    ∃ c : L ⟶ pairs q f, c ≫ pairsFst q f = a ∧ c ≫ pairsSnd q f = b ∧ c ≫ pairsProj q f = x := by
  refine ⟨pullback.lift (CartesianMonoidalCategory.lift a b) x ?_, ?_, ?_, pullback.lift_snd _ _ _⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [ha, hb]
  · rw [pairsFst, pullback.lift_fst_assoc, lift_fst]
  · rw [pairsSnd, pullback.lift_fst_assoc, lift_snd]

/-- The square of pairs is a pullback. -/
theorem isPullback_pairs :
    IsPullback (pullback.fst (proj q f (NFin.pt 1) ⊗ₘ proj q f (NFin.pt 1))
        (CartesianMonoidalCategory.lift (𝟙 P) (𝟙 P))) (pairsProj q f)
      (proj q f (NFin.pt 1) ⊗ₘ proj q f (NFin.pt 1))
      (CartesianMonoidalCategory.lift (𝟙 P) (𝟙 P)) :=
  IsPullback.of_hasPullback _ _

section Fibration

variable [Quasicategory S] [Quasicategory P] (hq : IsCoCartesianFamily q)

include hq

omit [Quasicategory S] [Quasicategory P] in
/-- Pairs form a coCartesian fibration over the parameters. -/
theorem isCoCartesianFibration_pairsProj : IsCoCartesianFibration (pairsProj q f) :=
  ((isCoCartesianFibration_proj hq.1).tensorHom (isCoCartesianFibration_proj hq.1)).of_isPullback
    isPullback_pairs

omit [Quasicategory S] [Quasicategory P] hq in
/-- A pair of coCartesian edges is coCartesian. -/
theorem isCoCartesianEdge_pairs {e : (pairs q f) _⦋1⦌}
    (h₀ : IsCoCartesianEdge (proj q f (NFin.pt 1)) ((pairsFst q f).app _ e))
    (h₁ : IsCoCartesianEdge (proj q f (NFin.pt 1)) ((pairsSnd q f).app _ e)) :
    IsCoCartesianEdge (pairsProj q f) e :=
  IsCoCartesianEdge.of_isPullback isPullback_pairs (IsCoCartesianEdge.tensorHom h₀ h₁)

variable {R : Fin 2 → (familyOver q f (NFin.pt 2) ⟶ familyOver q f (NFin.pt 1))}
  {Θ : Fin 2 → (familyOver q f (NFin.pt 2) ⊗ Δ[1] ⟶ X)}
  (hR : ∀ i, IsTransport (NFin.rho 2 i) (R i) (Θ i))
  {F : familyOver q f (NFin.pt 2) ⟶ pairs q f}
  (hF₀ : F ≫ pairsFst q f = R 0) (hF₁ : F ≫ pairsSnd q f = R 1)

omit [Quasicategory S] [Quasicategory P] hq in
include hR hF₀ in
/-- The projections lie over the parameters. -/
theorem toPairs_proj : F ≫ pairsProj q f = proj q f (NFin.pt 2) := by
  rw [← pairsFst_proj, reassoc_of% hF₀, (hR 0).comp_proj]

include hR hF₀ hF₁

/-- **The relative Segal equivalence.** -/
theorem isEquivalence_toPairs : IsEquivalence F := by
  have hq' := hq.1
  have hsrc := isCoCartesianFibration_proj (f := f) (v := NFin.pt 2) hq.1
  have htgt := isCoCartesianFibration_pairsProj (f := f) hq
  have hFs := toPairs_proj hR hF₀
  suffices h : ∀ (r : familyOver q f (NFin.pt 2) ⟶ P) (hr : F ≫ pairsProj q f = r),
      IsCoCartesianFibration r → (∀ e, IsCoCartesianEdge r e →
        IsCoCartesianEdge (pairsProj q f) (F.app _ e)) →
      (∀ p, IsEquivalence (fibreMap F hr p)) → IsEquivalence F by
    refine h _ hFs hsrc (fun e he => isCoCartesianEdge_pairs ?_ ?_) fun p => ?_
    · rw [← NatTrans.comp_app_apply, hF₀]
      exact (hR 0).isCoCartesianEdge_app hq.1 e he
    · rw [← NatTrans.comp_app_apply, hF₁]
      exact (hR 1).isCoCartesianEdge_app hq.1 e he
    -- the fibre over a vertex
    let h : (Δ[0] : SSet.{u}) ⟶ P := SSet.const p
    let G := h ▷ NFin.{u} ≫ f ▷ NFin.{u}
    let A (v : NFin.{u} _⦋0⦌) : SSet.{u} := (sectionsAt q G v : SSet.{u})
    have hC : IsSymmetricMonoidal (coCartesianSectionsProj q G) := by
      have := hq.isSymmetricMonoidal_sections (h ≫ f)
      rwa [comp_whiskerRight] at this
    have hC' := hC.isCoCartesianFibration
    choose φ hφ using fun i => exists_map hq.1 (R i) (hR i).comp_proj
      ((hR i).isCoCartesianEdge_app hq.1) h
    obtain ⟨G', hG', hGe⟩ := hC.segal 2
    have hφe : IsEquivalence (Limits.Pi.lift φ) := hGe.of_areNaturallyEquivalent
      (AreNaturallyEquivalent.pi_lift fun i => (hG' i).areNaturallyEquivalent hC' rfl
        ((hR i).isAssociatedFunctor hq.1 h (hφ i)))
    have := exists_isIso_toFibre (f := f) (v := NFin.pt 2) hq.1 p
    have := exists_isIso_toFibre (f := f) (v := NFin.pt 1) hq.1 p
    -- pairs in the fibre are pairs of sections
    let F₁ : SSet.{u} := (fibre (proj q f (NFin.pt 1)) p : SSet.{u})
    let split : (∏ᶜ fun _ : Fin 2 => A (NFin.pt 1)) ⟶ F₁ ⊗ F₁ :=
      CartesianMonoidalCategory.lift (Pi.π _ 0 ≫ toFibre q f (NFin.pt 1) p)
        (Pi.π _ 1 ≫ toFibre q f (NFin.pt 1) p)
    let merge : F₁ ⊗ F₁ ⟶ ∏ᶜ fun _ : Fin 2 => A (NFin.pt 1) :=
      Limits.Pi.lift ![fst _ _ ≫ inv (toFibre q f (NFin.pt 1) p),
        snd _ _ ≫ inv (toFibre q f (NFin.pt 1) p)]
    have : IsIso split := by
      refine ⟨merge, Pi.hom_ext _ _ fun i => ?_, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
      · fin_cases i <;> simp [split, merge]
      · simp [split, merge]
      · simp [split, merge]
    let members : (fibre (pairsProj q f) p : SSet.{u}) ⟶ F₁ ⊗ F₁ :=
      CartesianMonoidalCategory.lift (fibreMap (pairsFst q f) (pairsFst_proj q f) p)
        (fibreMap (pairsSnd q f) (pairsSnd_proj q f) p)
    obtain ⟨c, hc₀, hc₁, hcp⟩ := exists_pair (q := q) (f := f)
      (a := fst F₁ F₁ ≫ (fibre _ p).ι) (b := snd F₁ F₁ ≫ (fibre _ p).ι) (x := SSet.const p)
      (by rw [Category.assoc, fibre_ι_comp, comp_const])
      (by rw [Category.assoc, fibre_ι_comp, comp_const])
    have : IsIso members := by
      refine ⟨Subcomplex.lift c (range_le_fibre _ _ _ hcp), ?_, ?_⟩
      · rw [← cancel_mono (fibre (pairsProj q f) p).ι, Category.assoc, Subcomplex.lift_ι,
          Category.id_comp]
        refine pairs_hom_ext ?_ ?_
        · simp [members, hc₀, fibreMap]
        · simp [members, hc₁, fibreMap]
      · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, lift_fst, Category.id_comp,
            ← cancel_mono (fibre (proj q f (NFin.pt 1)) p).ι, Category.assoc, fibreMap,
            Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, hc₀]
        · rw [Category.assoc, lift_snd, Category.id_comp,
            ← cancel_mono (fibre (proj q f (NFin.pt 1)) p).ι, Category.assoc, fibreMap,
            Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, hc₁]
    have key : fibreMap F hFs p =
        inv (toFibre q f (NFin.pt 2) p) ≫ Limits.Pi.lift φ ≫ split ≫ inv members := by
      rw [IsIso.eq_inv_comp, ← cancel_mono members]
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, Category.assoc, Category.assoc, lift_fst, lift_fst,
          Pi.lift_π_assoc, toFibre_comp_fibreMap (R 0) (hR 0).comp_proj p (hφ 0),
          ← cancel_mono (fibre (proj q f (NFin.pt 1)) p).ι]
        simp [fibreMap, hF₀]
      · rw [Category.assoc, Category.assoc, Category.assoc, lift_snd, lift_snd,
          Pi.lift_π_assoc, toFibre_comp_fibreMap (R 1) (hR 1).comp_proj p (hφ 1),
          ← cancel_mono (fibre (proj q f (NFin.pt 1)) p).ι]
        simp [fibreMap, hF₁]
    have := hsrc.1
    have : Quasicategory (fibre (proj q f (NFin.pt 2)) p : SSet.{u}) := quasicategory_fibre _ _
    have := hφe.1
    have := hφe.2.1
    have : Quasicategory (F₁ ⊗ F₁ : SSet.{u}) := quasicategory_of_iso (asIso split)
    exact key ▸ (isEquivalence_of_isIso (inv (toFibre q f (NFin.pt 2) p))).comp
      (hφe.comp ((isEquivalence_of_isIso split).comp (isEquivalence_of_isIso (inv members))))
  rintro r rfl hr hc hfib
  exact isEquivalence_of_fibrewise htgt hr hc hfib

omit hR hF₀ hF₁ in
include hR in
/-- **The pairing.**  Two families of objects over `{*, 1}` with the same parameters are, up to
invertible transformations over the parameters, the projections of a family over `{*, 1, 2}`,
which moves along coCartesian edges where both of them do. -/
theorem exists_pairing (a b : L ⟶ familyOver q f (NFin.pt 1))
    (hab : a ≫ proj q f (NFin.pt 1) = b ≫ proj q f (NFin.pt 1)) :
    ∃ (c : L ⟶ familyOver q f (NFin.pt 2)) (H₀ H₁ : L ⊗ Δ[1] ⟶ familyOver q f (NFin.pt 1)),
      c ≫ proj q f (NFin.pt 2) = a ≫ proj q f (NFin.pt 1) ∧
      (ι₀ ≫ H₀ = c ≫ R 0 ∧ ι₁ ≫ H₀ = a ∧
        H₀ ≫ proj q f (NFin.pt 1) = fst _ _ ≫ a ≫ proj q f (NFin.pt 1) ∧
        IsInvertibleTransformation H₀) ∧
      (ι₀ ≫ H₁ = c ≫ R 1 ∧ ι₁ ≫ H₁ = b ∧
        H₁ ≫ proj q f (NFin.pt 1) = fst _ _ ≫ a ≫ proj q f (NFin.pt 1) ∧
        IsInvertibleTransformation H₁) ∧
      ∀ e : L _⦋1⦌, IsCoCartesianEdge (proj q f (NFin.pt 1)) (a.app _ e) →
        IsCoCartesianEdge (proj q f (NFin.pt 1)) (b.app _ e) →
        IsCoCartesianEdge (proj q f (NFin.pt 2)) (c.app _ e) := by
  obtain ⟨F, hF₀, hF₁, hFs⟩ := exists_pair (q := q) (f := f) (hR 0).comp_proj (hR 1).comp_proj
  obtain ⟨w, hw₀, hw₁, hwp⟩ := exists_pair (q := q) (f := f) rfl hab.symm
  have hsrc := isCoCartesianFibration_proj (f := f) (v := NFin.pt 2) hq.1
  have htgt := isCoCartesianFibration_pairsProj (f := f) hq
  have := htgt.1
  have : Quasicategory (pairs q f) := quasicategory_of_innerFibration (pairsProj q f)
  have hFe := isEquivalence_toPairs hq hR hF₀ hF₁
  obtain ⟨J, -, N, hJ, -, hN₀, hN₁, hN, hNi⟩ := hFe.exists_inverse_over_isofibration
    (isIsofibration_of_isCoCartesianFibration hsrc) hFs
  have := (isCoCartesianFibration_proj (f := f) (v := NFin.pt 1) hq.1).1
  have : Quasicategory (familyOver q f (NFin.pt 1)) :=
    quasicategory_of_innerFibration (proj q f (NFin.pt 1))
  have hends : ∀ (π : pairs q f ⟶ familyOver q f (NFin.pt 1)),
      π ≫ proj q f (NFin.pt 1) = pairsProj q f →
      ι₀ ≫ w ▷ Δ[1] ≫ N ≫ π = w ≫ J ≫ F ≫ π ∧ ι₁ ≫ w ▷ Δ[1] ≫ N ≫ π = w ≫ π ∧
        (w ▷ Δ[1] ≫ N ≫ π) ≫ proj q f (NFin.pt 1) = fst _ _ ≫ a ≫ proj q f (NFin.pt 1) ∧
        IsInvertibleTransformation (w ▷ Δ[1] ≫ N ≫ π) := fun π hπ => by
    refine ⟨?_, ?_, ?_, fun k => ?_⟩
    · rw [show ι₀ ≫ w ▷ Δ[1] ≫ N ≫ π = w ≫ (ι₀ ≫ N) ≫ π from rfl, hN₀]
      simp only [Category.assoc]
    · rw [show ι₁ ≫ w ▷ Δ[1] ≫ N ≫ π = w ≫ (ι₁ ≫ N) ≫ π from rfl, hN₁, Category.id_comp]
    · rw [Category.assoc, Category.assoc, hπ, hN, whiskerRight_fst_assoc, hwp]
    · refine (isInvertibleEdge_iff_edge _).2 ?_
      obtain ⟨I⟩ := (isInvertibleEdge_iff_edge _).1 (hNi (w.app _ k))
      refine ⟨(I.map π).ofEq ?_⟩
      rw [Edge.mk'_edge, SSet.Edge.mk'_edge]
      refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
      rw [Category.assoc]
      refine congrArg SSet.yonedaEquiv ?_
      rw [← Category.assoc (CartesianMonoidalCategory.lift _ _) (w ▷ _), lift_whiskerRight,
        const_comp]
  obtain ⟨e₀, e₁, e₂, e₃⟩ := hends (pairsFst q f) (pairsFst_proj q f)
  obtain ⟨g₀, g₁, g₂, g₃⟩ := hends (pairsSnd q f) (pairsSnd_proj q f)
  refine ⟨w ≫ J, _, _, by rw [Category.assoc, hJ, hwp],
    ⟨by rw [e₀, hF₀, Category.assoc], e₁.trans hw₀, e₂, e₃⟩,
    ⟨by rw [g₀, hF₁, Category.assoc], g₁.trans hw₁, g₂, g₃⟩, fun e ha hb => ?_⟩
  refine hFe.isCoCartesianEdge_of_map hFs hsrc htgt (fun d hd => isCoCartesianEdge_pairs ?_ ?_)
    _ ?_
  · rw [← NatTrans.comp_app_apply, hF₀]
    exact (hR 0).isCoCartesianEdge_app hq.1 d hd
  · rw [← NatTrans.comp_app_apply, hF₁]
    exact (hR 1).isCoCartesianEdge_app hq.1 d hd
  obtain ⟨N', hN'₀, hN'₁, -, hN'i⟩ := MapEdge.exists_cls_comp_eq_id N hN₀ hN₁ hNi
  have hwe : IsCoCartesianEdge (pairsProj q f) (w.app _ e) :=
    isCoCartesianEdge_pairs (by rw [← NatTrans.comp_app_apply, hw₀]; exact ha)
      (by rw [← NatTrans.comp_app_apply, hw₁]; exact hb)
  have := isCoCartesianEdge_app_end htgt.1 N' (w.app _ e) (by rw [hN'₀]; exact hwe) fun k =>
    isCoCartesianEdge_of_isInvertibleEdge htgt.1 (Edge.mk' _)
      ((isInvertibleEdge_iff_edge _).1 (hN'i k))
  rw [hN'₁] at this
  exact this

end Fibration

end familyOver

end InfinityCat
