/-
The grading of state spaces of webs for two pigments, where the variables are zero.
-/
import Canon.Lemmas.FoamCategories.KhRTwo.Reduction
import Canon.Lemmas.FoamCategories.KhRTwo.Rotation
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovesFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecialChain
import Canon.Lemmas.LinkPoly.FoamEvaluation.RationalCoefficients
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceGrading
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamFamilies

/-!
# The grading of state spaces for two pigments

The state space of a web for two pigments at zero has the products of different circles as a basis.
For a suitable choice of the generator these products are homogeneous, in degree twice the number of
factors less the number of circles: the degrees of the colourings are symmetric about zero.

## Main results

* `FoamCat.KhRTwo.exists_gradedReduction`: the graded state space of a resolution at zero.
-/

open GlFoam GlFoam.FoamBetween LinkPoly.FoamEvaluation FloerLinks.ClassCyclic MvPolynomial
open FloerLinks.Window

noncomputable section

namespace FoamCat.KhRTwo

set_option maxSynthPendingDepth 3

/-- **Projections** of a graded module. -/
theorem exists_projection {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {P : ℤ → Submodule R M} (hP : DirectSum.IsInternal P) (j : ℤ) :
    ∃ π : M →ₗ[R] M, ∀ i, ∀ x ∈ P i, π x = if i = j then x else 0 := by
  refine ⟨(P j).subtype ∘ₗ DirectSum.component R ℤ _ j ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hP).symm.toLinearMap, fun i x hx => ?_⟩
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hP).symm x =
      DirectSum.lof R ℤ (fun e => P e) i ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of P i ⟨x, hx⟩).symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h, DirectSum.component.of]
  split_ifs with he
  · subst he; rfl
  · rfl

variable {N : ℕ} {Γ : PlaneWeb}

/-- A dot raises the degree by two. -/
theorem dotMap_mem_part (h : CovectorsSeparate N Γ) (e : Fin Γ.numEdges) {j : ℤ}
    {x : StateSpace N ℤ Γ} (hx : x ∈ StateSpace.part N ℤ Γ j) :
    dotMap h e x ∈ StateSpace.part N ℤ Γ (j + 2) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, F, hp, hF, rfl, rfl⟩ := hx
    rw [map_smul, dotMap_foamClass]
    by_cases h₀ : ∀ f, (F.decoration f).1 ≠ 0
    · obtain ⟨hhom, hdeg⟩ := F.withTopDot_degree (N := N) (e := e) (Γ.thickness_pos e).ne' hF h₀
      exact Submodule.subset_span ⟨p, n, F.withTopDot e, hp, hhom, by rw [hdeg]; ring, rfl⟩
    · have h₁ : StateSpace.foamClass N ℤ (F.withTopDot e) = 0 := by
        rw [← classOfVector_colourVector, ← map_zero (classOfVector N Γ)]
        congr 1
        refine Subtype.ext (funext fun γ => ?_)
        show colourVector N (F.withTopDot e) γ = 0
        rw [F.colourVector_withTopDot, colourVector_eq_zero_of_decoration F h₀, Pi.zero_apply,
          zero_mul]
      rw [h₁, smul_zero]
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ a hx

/-- The projections keep the multiples of symmetric polynomials without constant term. -/
theorem projection_mem_augmentation {j : ℤ} {π : StateSpace N ℤ Γ →ₗ[ℤ] StateSpace N ℤ Γ}
    (hπ : ∀ i, ∀ x ∈ StateSpace.part N ℤ Γ i, π x = if i = j then x else 0)
    {x : StateSpace N ℤ Γ} (hx : x ∈ DrawnDiagram.augmentationIdeal N ℤ •
      (⊤ : Submodule (SymPoly N ℤ) (StateSpace N ℤ Γ))) :
    π x ∈ DrawnDiagram.augmentationIdeal N ℤ •
      (⊤ : Submodule (SymPoly N ℤ) (StateSpace N ℤ Γ)) := by
  refine Submodule.smul_induction_on (p := fun y => π y ∈ DrawnDiagram.augmentationIdeal N ℤ •
      (⊤ : Submodule (SymPoly N ℤ) (StateSpace N ℤ Γ))) hx
    (fun a ha y _ => ?_) fun y z hy hz => by rw [map_add]; exact add_mem hy hz
  refine Submodule.iSup_induction (StateSpace.part N ℤ Γ)
    (motive := fun y => π (a • y) ∈ DrawnDiagram.augmentationIdeal N ℤ •
      (⊤ : Submodule (SymPoly N ℤ) (StateSpace N ℤ Γ)))
    ((StateSpace.iSup_part N ℤ Γ).ge (Submodule.mem_top (x := y))) (fun e y hy => ?_)
    (by rw [smul_zero, map_zero]; exact zero_mem _)
    fun y z hy hz => by rw [smul_add, map_add]; exact add_mem hy hz
  have ea : a = ∑ n ∈ Finset.range (a.1.totalDegree + 1), symmetricComponent n a :=
    Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact (MvPolynomial.sum_homogeneousComponent a.1).symm)
  rw [ea, Finset.sum_smul, map_sum]
  refine Submodule.sum_mem _ fun n _ => ?_
  have hn : symmetricComponent n a ∈ DrawnDiagram.augmentationIdeal N ℤ := by
    rw [DrawnDiagram.augmentationIdeal, RingHom.mem_ker]
    show MvPolynomial.constantCoeff (MvPolynomial.homogeneousComponent n a.1) = 0
    rw [MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h
    · exact ha
    · rfl
  rw [hπ _ _ (StateSpace.smul_mem_part N ℤ (p := symmetricComponent n a) (d := n)
    (MvPolynomial.homogeneousComponent_isHomogeneous _ _) hy)]
  split_ifs
  · exact Submodule.smul_mem_smul hn trivial
  · exact zero_mem _

/-- The integral multiples of symmetric polynomials without constant term. -/
abbrev nullPart (N : ℕ) (Γ : PlaneWeb) : Submodule (SymPoly N ℤ) (StateSpace N ℤ Γ) :=
  DrawnDiagram.augmentationIdeal N ℤ • ⊤

/-- At zero the coordinates of an integral class in the null part vanish. -/
theorem evalZero_repr_eq_zero {n : ℕ} (b : Module.Basis (Fin n) (SymPoly N ℚ) (StateSpace N ℚ Γ))
    {x : StateSpace N ℤ Γ} (hx : x ∈ nullPart N Γ) (a : Fin n) :
    evalZero N ℚ (b.repr (StateSpace.toRat N Γ x) a) = 0 := by
  refine Submodule.smul_induction_on
    (p := fun x => evalZero N ℚ (b.repr (StateSpace.toRat N Γ x) a) = 0) hx
    (fun s hs y _ => ?_) fun y z hy hz => by
      rw [map_add, map_add, Finsupp.add_apply, map_add, hy, hz, add_zero]
  have h₀ : evalZero N ℚ (symPolyRat N s) = 0 := by
    show constantCoeff (MvPolynomial.map (Int.castRingHom ℚ) s.1) = 0
    rw [constantCoeff_map, show constantCoeff s.1 = 0 from hs, map_zero]
  rw [LinearMap.map_smulₛₗ, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, h₀, zero_mul]

/-- An integral class whose coordinates vanish at zero has a multiple in the null part. -/
theorem exists_zsmul_mem_nullPart {n : ℕ}
    (b : Module.Basis (Fin n) (SymPoly N ℚ) (StateSpace N ℚ Γ)) {x : StateSpace N ℤ Γ}
    (hx : ∀ a, evalZero N ℚ (b.repr (StateSpace.toRat N Γ x) a) = 0) :
    ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ nullPart N Γ := by
  suffices h : ∃ m : ℤ, m ≠ 0 ∧ ∃ y ∈ nullPart N Γ,
      StateSpace.toRat N Γ y = m • StateSpace.toRat N Γ x by
    obtain ⟨m, hm, y, hy, h⟩ := h
    refine ⟨m, hm, ?_⟩
    rwa [← StateSpace.toRat_injective (h.trans (map_zsmul _ _ _).symm)]
  rw [← b.sum_repr (StateSpace.toRat N Γ x)]
  refine Finset.sum_induction _ (fun z => ∃ m : ℤ, m ≠ 0 ∧ ∃ y ∈ nullPart N Γ,
    StateSpace.toRat N Γ y = m • z) ?_ ⟨1, one_ne_zero, 0, zero_mem _, by simp⟩ fun a _ => ?_
  · rintro z z' ⟨m, hm, y, hy, h⟩ ⟨m', hm', y', hy', h'⟩
    refine ⟨m * m', mul_ne_zero hm hm', m' • y + m • y', add_mem (zsmul_mem hy _) (zsmul_mem hy' _),
      ?_⟩
    rw [map_add, map_zsmul, map_zsmul, h, h', smul_add, ← mul_smul, ← mul_smul, mul_comm m' m]
  · obtain ⟨m, p, hm, hp, -, h₀⟩ := exists_zsmul_eq_symPolyRat N (b.repr (StateSpace.toRat N Γ x) a)
    obtain ⟨m', y, hm', hy⟩ := StateSpace.exists_zsmul_eq_toRat (b a)
    refine ⟨m * m', mul_ne_zero hm hm', p • y, Submodule.smul_mem_smul (h₀ (hx a)) trivial, ?_⟩
    rw [LinearMap.map_smulₛₗ, hp, hy, smul_assoc, smul_comm _ m', ← mul_smul]

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- With all circles exchanged a colouring has the opposite degree. -/
theorem colouringDegree_exchange (c : {e : Fin Γ.numEdges // Γ.thickness e = 1} → C)
    {γ : Fin Γ.numEdges → Finset (Fin 2)} (hγ : Γ.IsColouring γ) :
    Γ.colouringDegree (exchange c γ Finset.univ) = -Γ.colouringDegree γ := by
  have hmem : ∀ e, (0 ∈ exchange c γ Finset.univ e ↔ 1 ∈ γ e) ∧
      (1 ∈ exchange c γ Finset.univ e ↔ 0 ∈ γ e) := fun e => by
    have main : ∀ s : Finset (Fin 2), 0 < s.card →
        (s.card = 1 → (0 ∈ sᶜ ↔ 1 ∈ s) ∧ (1 ∈ sᶜ ↔ 0 ∈ s)) ∧
          (s.card ≠ 1 → (0 ∈ s ↔ 1 ∈ s) ∧ (1 ∈ s ↔ 0 ∈ s)) := by decide
    have h := main (γ e) (hγ.1 e ▸ Γ.thickness_pos e)
    unfold exchange
    split_ifs with h₁ h₂
    · exact h.1 ((hγ.1 e).trans h₁)
    · exact absurd (Finset.mem_univ _) h₂
    · exact h.2 ((hγ.1 e).trans_ne h₁)
  have hdeg : ∀ γ' : Fin Γ.numEdges → Finset (Fin 2),
      Γ.colouringDegree γ' = Γ.bichromeRotation γ' 0 1 := fun γ' => by
    simp [PlaneWeb.colouringDegree, Fin.sum_univ_two]
  rw [hdeg, hdeg, ← bichromeRotation_comm hγ]
  simp only [PlaneWeb.bichromeRotation, PlaneWeb.IsBichrome, PlaneWeb.bichromeSource,
    PlaneWeb.bichromeTarget, (hmem _).1, (hmem _).2]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr

/-- **The degrees of a homogeneous basis are symmetric.** -/
theorem exists_deg_eq_neg {c : {e : Fin Γ.numEdges // Γ.thickness e = 1} → C}
    (hc : IsCircleMap c) {n : ℕ} {deg : Fin n → ℤ}
    (h : Γ.moyEvaluation 2 = ∑ a, LaurentPolynomial.T (deg a)) (a : Fin n) :
    ∃ a', deg a' = -deg a := by
  classical
  have hcount : ∀ t : ℤ, ((Γ.colourings 2).filter fun γ => Γ.colouringDegree γ = t).card =
      (Finset.univ.filter fun a => deg a = t).card := fun t => by
    have ht := congr_arg (fun p : LaurentPolynomial ℤ => p.coeff t) h
    simp only [PlaneWeb.moyEvaluation, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      LaurentPolynomial.T_apply, Finset.sum_boole] at ht
    exact_mod_cast ht
  obtain ⟨γ, hγ⟩ := Finset.card_pos.1 ((hcount (deg a)).ge.trans_lt' (Finset.card_pos.2
    ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, rfl⟩⟩))
  obtain ⟨hγ, hd⟩ := Finset.mem_filter.1 hγ
  have hγ' := (Finset.mem_filter.1 hγ).2
  obtain ⟨a', ha'⟩ := Finset.card_pos.1 ((hcount (-deg a)).le.trans_lt' (Finset.card_pos.2
    ⟨exchange c γ Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hc.isColouring_exchange hγ' _⟩, by rw [colouringDegree_exchange c hγ', hd]⟩⟩))
  exact ⟨a', (Finset.mem_filter.1 ha').2⟩

/-- **The lowest degree** is minus the number of circles. -/
theorem lowest_degree_eq {c : {e : Fin Γ.numEdges // Γ.thickness e = 1} → C} (hc : IsCircleMap c)
    (hb : HasHomogeneousBasis 2 Γ) {κ : StateSpace 2 ℤ Γ →+ (Finset C → ℤ)}
    (hsurj : Function.Surjective κ) (hker : ∀ x, κ x = 0 ↔ x ∈ nullPart 2 Γ) {d : ℤ}
    (hdeg : ∀ j, ∀ x ∈ StateSpace.part 2 ℤ Γ j, ∀ S, κ x S ≠ 0 → d + 2 * S.card = j) :
    d = -Fintype.card C := by
  obtain ⟨n, b, deg, hbdeg, hrepr, hmoy⟩ := hb
  have hA : ∀ a, ∃ S : Finset C, d + 2 * S.card = deg a := fun a => by
    obtain ⟨m, x, hm, hx⟩ := StateSpace.exists_zsmul_eq_toRat (b a)
    have hpart : x ∈ StateSpace.part 2 ℤ Γ (deg a) := StateSpace.toRat_mem_part_iff.1 <| by
      rw [hx]
      exact (StateSpace.part 2 ℚ Γ _).smul_of_tower_mem m (hbdeg a)
    by_contra! hne
    have h₀ : κ x = 0 := funext fun S => by
      by_contra hS
      exact hne S (hdeg _ x hpart S hS)
    have h₁ := evalZero_repr_eq_zero b ((hker x).1 h₀) a
    rw [hx, map_zsmul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same, map_zsmul, map_one,
      zsmul_one] at h₁
    exact hm (by exact_mod_cast h₁)
  have hB : ∀ S : Finset C, ∃ a, deg a = d + 2 * S.card := fun S => by
    obtain ⟨x, hx, hxS⟩ : ∃ x ∈ StateSpace.part 2 ℤ Γ (d + 2 * S.card), κ x S ≠ 0 := by
      by_contra! h
      obtain ⟨y, hy⟩ := hsurj (Pi.single S 1)
      have h₀ : κ y S = 0 := Submodule.iSup_induction (StateSpace.part 2 ℤ Γ)
        (motive := fun y => κ y S = 0)
        ((StateSpace.iSup_part 2 ℤ Γ).ge (Submodule.mem_top (x := y)))
        (fun i x hx => by_contra fun hS => hS (h x (hdeg i x hx S hS ▸ hx))) (by simp)
        fun y z hy hz => by rw [map_add, Pi.add_apply, hy, hz, add_zero]
      rw [hy, Pi.single_eq_same] at h₀
      exact one_ne_zero h₀
    by_contra! h
    obtain ⟨m, hm, h₀⟩ := exists_zsmul_mem_nullPart b fun a =>
      hrepr _ _ (StateSpace.toRat_mem_part hx) a (h a)
    rw [← hker, map_zsmul] at h₀
    exact hxS ((mul_eq_zero.1 (congr_fun h₀ S)).resolve_left hm)
  obtain ⟨a₀, h₀⟩ := hB ∅
  obtain ⟨a₁, h₁⟩ := hB Finset.univ
  obtain ⟨a₀', h₀'⟩ := exists_deg_eq_neg hc hmoy a₀
  obtain ⟨a₁', h₁'⟩ := exists_deg_eq_neg hc hmoy a₁
  obtain ⟨S₀, hS₀⟩ := hA a₀'
  obtain ⟨S₁, hS₁⟩ := hA a₁'
  have hc₀ := S₀.card_le_univ
  rw [Finset.card_empty] at h₀
  rw [Finset.card_univ] at h₁
  omega

/-- **The graded state space where the variables are zero**, for a web with splittings. -/
theorem exists_gradedReduction_of_splitting (hs : HasIntegralSplitting 2 Γ)
    {γ₀ : Fin Γ.numEdges → Finset (Fin 2)}
    (hg : HasGeneratorOn ⊥ 0 1 (classOf (Γ := Γ) 0 1 γ₀)) (hb : HasHomogeneousBasis 2 Γ)
    {c : {e : Fin Γ.numEdges // Γ.thickness e = 1} → C} (hc : IsCircleMap c)
    (hγ₀ : Γ.IsColouring γ₀) :
    ∃ κ : StateSpace 2 ℤ Γ →+ (Finset C → ℤ), Function.Surjective κ ∧
      (∀ x, κ x = 0 ↔ x ∈ nullPart 2 Γ) ∧
      (∀ e x, κ (dotMap hs.covectorsSeparate e.1 x) = pigmentSign γ₀ e.1 • raise {c e} (κ x)) ∧
      ∀ j, ∀ x ∈ StateSpace.part 2 ℤ Γ j, ∀ S, κ x S ≠ 0 →
        2 * (S.card : ℤ) - Fintype.card C = j := by
  obtain ⟨κ, hsurj, hker, hdot⟩ := exists_reduction hs hg hc hγ₀
  choose π hπ using fun j => exists_projection (StateSpace.isInternal_part 2 ℤ Γ) j
  let Q : ℤ → Submodule ℤ (Finset C → ℤ) := fun j =>
    (StateSpace.part 2 ℤ Γ j).map κ.toIntLinearMap
  have hQ : ∀ {j x}, x ∈ StateSpace.part 2 ℤ Γ j → κ x ∈ Q j := fun hx =>
    Submodule.mem_map_of_mem (f := κ.toIntLinearMap) hx
  let g : ℤ → {g : StateSpace 2 ℤ Γ →+ (Finset C → ℤ) // κ.ker ≤ g.ker} := fun j =>
    ⟨κ.comp (π j).toAddMonoidHom, fun x hx =>
      (hker _).2 (projection_mem_augmentation (hπ j) ((hker x).1 hx))⟩
  let p : ℤ → (Finset C → ℤ) →ₗ[ℤ] (Finset C → ℤ) := fun j =>
    (κ.liftOfSurjective hsurj (g j)).toIntLinearMap
  have hp : ∀ j x, p j (κ x) = κ (π j x) := fun j x =>
    AddMonoidHom.liftOfRightInverse_comp_apply κ _ (Function.rightInverse_surjInv hsurj) (g j) x
  have h₁ : ∀ i j, ∀ v ∈ Q i, p j v = if i = j then v else 0 := by
    rintro i j _ ⟨x, hx, rfl⟩
    show p j (κ x) = if i = j then κ x else 0
    rw [hp, hπ j i x hx]
    split_ifs
    · rfl
    · exact map_zero κ
  have h₂ : ⨆ j, Q j = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨x, rfl⟩ := hsurj v
    exact Submodule.iSup_induction (StateSpace.part 2 ℤ Γ) (motive := fun x => κ x ∈ ⨆ j, Q j)
      ((StateSpace.iSup_part 2 ℤ Γ).ge (Submodule.mem_top (x := x)))
      (fun i x hx => Submodule.mem_iSup_of_mem i (hQ hx)) (by rw [map_zero]; exact zero_mem _)
      fun x y hx hy => by rw [map_add]; exact add_mem hx hy
  have h₃ : ∀ a j, ∀ v ∈ Q j, raise {a} v ∈ Q (j + 2) := by
    rintro a j _ ⟨x, hx, rfl⟩
    obtain ⟨e, rfl⟩ := hc.surjective a
    have hsign : pigmentSign γ₀ e.1 * pigmentSign γ₀ e.1 = 1 := by
      unfold pigmentSign; split_ifs <;> rfl
    have h := Submodule.smul_mem _ (pigmentSign γ₀ e.1)
      (hQ (dotMap_mem_part hs.covectorsSeparate e.1 hx))
    rwa [hdot, smul_smul, hsign, one_smul] at h
  obtain ⟨E, d, hE, hEd⟩ := exists_homogeneous_coordinates p h₁ h₂ h₃
  have hker' : ∀ x, (E.toAddMonoidHom.comp κ) x = 0 ↔ x ∈ nullPart 2 Γ := fun x =>
    E.map_eq_zero_iff.trans (hker x)
  have hsurj' : Function.Surjective (E.toAddMonoidHom.comp κ) := E.surjective.comp hsurj
  have hd := lowest_degree_eq hc hb hsurj' hker' (d := d) fun j x hx S hS => hEd j _ (hQ hx) S hS
  refine ⟨_, hsurj', hker', fun e x => ?_, fun j x hx S hS => ?_⟩
  · show E (κ _) = pigmentSign γ₀ e.1 • raise {c e} (E (κ x))
    rw [hdot, map_zsmul, hE]
  · rw [← hEd j _ (hQ hx) S hS, hd]
    exact sub_eq_neg_add _ _

/-- **The graded state space where the variables are zero.**  It has the products of different
circles as a basis, with degree twice the number of factors less the number of circles, and a dot
is its circle up to sign. -/
theorem exists_gradedReduction (D : DrawnDiagram) (r : D.State)
    {c : {e : Fin (D.resolution r).numEdges // (D.resolution r).thickness e = 1} → C}
    (hc : IsCircleMap c) {γ₀ : Fin (D.resolution r).numEdges → Finset (Fin 2)}
    (hγ₀ : (D.resolution r).IsColouring γ₀) :
    ∃ κ : StateSpace 2 ℤ (D.resolution r) →+ (Finset C → ℤ), Function.Surjective κ ∧
      (∀ x, κ x = 0 ↔ x ∈ nullPart 2 (D.resolution r)) ∧
      (∀ e x, κ (dotMap (D.isDualWeb_resolution 2 r).separate e.1 x) =
        pigmentSign γ₀ e.1 • raise {c e} (κ x)) ∧
      ∀ j, ∀ x ∈ StateSpace.part 2 ℤ (D.resolution r) j, ∀ S, κ x S ≠ 0 →
        2 * (S.card : ℤ) - Fintype.card C = j :=
  exists_gradedReduction_of_splitting (D.hasIntegralSplitting_resolution 2 r)
    (isClassCyclicOver_resolution (N := 2) (𝓡 := fun _ _ => ⊥) (fun a b hab => ⟨fun {x} ha hb => by
      exfalso
      revert a b x
      decide⟩) D r 0 1 (by decide) γ₀ hγ₀)
    (D.hasDualFamilies_resolution_of_moves 2 (isTraceInvariant_hasDualFamilies 2)
      (Brick.brickMoves_hasDualFamilies 2) r).hasHomogeneousBasis hc hγ₀

end FoamCat.KhRTwo

end
