/-
Strings of charges in the toric code on the half space.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.ToricCommute
import Canon.Lemmas.HigherFusion.WalkerWang.SpoiledState
import Canon.Lemmas.HigherFusion.WalkerWang.TermBounds

/-!
# Strings of charges in the toric code

A labelling by signs acts on configurations site by site, as the product of the label flips along
the edges where it is `-1`. Where it is closed it commutes with the terms, where it is open it
exchanges admissible configurations with inadmissible ones. The flip of a loop is absorbed by its
plaquette term, so a ground state does not see it, and the straight string on the boundary plane
may be pushed off any ball that avoids its ends.

## Main definitions

* `HigherFusion.WalkerWang.flipOp`: the operator of a labelling on a volume.
* `HigherFusion.WalkerWang.pathFlip`: the straight string from the origin along the first axis.
* `HigherFusion.WalkerWang.chargeOp`: the parity of the charges at finitely many nodes.

## Main results

* `HigherFusion.WalkerWang.commute_flipOp_vertexTerm`,
  `HigherFusion.WalkerWang.commute_flipOp_plaquetteTerm`
* `HigherFusion.WalkerWang.apply_flipOp_conj`: a ground state does not see a product of loops.
* `HigherFusion.WalkerWang.exists_deformed_path`: the string pushed off a window.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures LatticeConjectures.SignModel FusionTheory Quantum.Lattice

set_option synthInstance.maxSize 2000

/-! ### Flips of configurations -/

/-- What a labelling does at a site: the label of an edge is multiplied by its sign, the two free
labels of a node by the signs of their ends. -/
def siteFlip (f : Edge → ℤˣ) :
    ∀ y : Site, SiteState (signTheory false) y → SiteState (signTheory false) y
  | Sum.inl e => fun a => (show ℤˣ from a) * f e
  | Sum.inr x => fun s => sst false (s.1 * (semionState f x).1) (s.2.1 * (semionState f x).2.1)

/-- The nodes' states are determined by their first two labels. -/
theorem eq_sst (s : Σ a b c, (signTheory false).V a b c) : s = sst false s.1 s.2.1 := by
  obtain ⟨a, b, c, v⟩ := s
  obtain rfl : a * b = c := v.down
  rfl

/-- The two free labels at a node of the configuration of a labelling are read off two ends. -/
theorem semionState_labels (f : Edge → ℤˣ) (x : Node) :
    (semionState f x).1 = f (endEdge x
      (if 0 < intWeight ![1, 2, 3] (orderedEnds (decide (x.1.2.2 = 0)) x.2).1 then
        (orderedEnds (decide (x.1.2.2 = 0)) x.2).2.1
      else (orderedEnds (decide (x.1.2.2 = 0)) x.2).2.2)) ∧
    (semionState f x).2.1 = f (endEdge x
      (if 0 < intWeight ![1, 2, 3] (orderedEnds (decide (x.1.2.2 = 0)) x.2).1 then
        (orderedEnds (decide (x.1.2.2 = 0)) x.2).2.2
      else (orderedEnds (decide (x.1.2.2 = 0)) x.2).2.1)) := by
  simp only [semionState]
  by_cases h : 0 < intWeight ![1, 2, 3] (orderedEnds (decide (x.1.2.2 = 0)) x.2).1
  · rw [if_pos h, if_pos h, if_pos h]; exact ⟨rfl, rfl⟩
  · rw [if_neg h, if_neg h, if_neg h]; exact ⟨rfl, rfl⟩

/-- The state of a node with two free labels. -/
theorem sst_congr {a a' b b' : ℤˣ} (ha : a = a') (hb : b = b') : sst false a b = sst false a' b' :=
  ha ▸ hb ▸ rfl

/-- Flips multiply. -/
theorem siteFlip_mul (f g : Edge → ℤˣ) (y : Site) (s : SiteState (signTheory false) y) :
    siteFlip (f * g) y s = siteFlip f y (siteFlip g y s) := by
  rcases y with e | x
  · change (show ℤˣ from s) * (f e * g e) = (show ℤˣ from s) * g e * f e
    rw [mul_comm (f e), mul_assoc]
  · refine sst_congr ?_ ?_
    · rw [(semionState_labels (f * g) x).1, Pi.mul_apply, mul_comm (f _),
        ← (semionState_labels f x).1, ← (semionState_labels g x).1]
      exact (mul_assoc _ _ _).symm
    · rw [(semionState_labels (f * g) x).2, Pi.mul_apply, mul_comm (f _),
        ← (semionState_labels f x).2, ← (semionState_labels g x).2]
      exact (mul_assoc _ _ _).symm

/-- The flip by no sign does nothing. -/
theorem siteFlip_one (y : Site) (s : SiteState (signTheory false) y) : siteFlip 1 y s = s := by
  rcases y with e | x
  · exact mul_one (show ℤˣ from s)
  · refine (sst_congr ?_ ?_).trans (eq_sst s).symm
    · rw [(semionState_labels 1 x).1]; exact mul_one _
    · rw [(semionState_labels 1 x).2]; exact mul_one _

variable {Λ X : Finset Site}

/-- A configuration flipped site by site. -/
noncomputable def flipped (f : Edge → ℤˣ) (c : ∀ y : Λ, Fin (localDim (signTheory false) y)) :
    ∀ y : Λ, Fin (localDim (signTheory false) y) := fun y =>
  Fintype.equivFin _ (siteFlip f y ((Fintype.equivFin _).symm (c y)))

/-- Flips of configurations multiply. -/
theorem flipped_mul (f g : Edge → ℤˣ) (c : ∀ y : Λ, Fin (localDim (signTheory false) y)) :
    flipped (f * g) c = flipped f (flipped g c) :=
  funext fun y => by
    simp only [flipped, siteFlip_mul]
    erw [Equiv.symm_apply_apply]

/-- The flip by no sign keeps configurations. -/
theorem flipped_one (c : ∀ y : Λ, Fin (localDim (signTheory false) y)) : flipped 1 c = c :=
  funext fun y => by
    simp only [flipped, siteFlip_one]
    erw [Equiv.apply_symm_apply]

/-- A flip is its own inverse. -/
theorem flipped_flipped (f : Edge → ℤˣ) (c : ∀ y : Λ, Fin (localDim (signTheory false) y)) :
    flipped f (flipped f c) = c := by
  rw [← flipped_mul, show f * f = 1 from funext fun e => Int.units_mul_self _, flipped_one]

/-- A labelling has no sign at the edges met at a site. -/
def IsTrivialAt (f : Edge → ℤˣ) : Site → Prop
  | Sum.inl e => f e = 1
  | Sum.inr x => ∀ e ∈ exampleLattice.ends x, f (endEdge x e) = 1

/-- A labelling closed everywhere on a node's ends changes no configuration there. -/
theorem flipped_apply_of_isTrivialAt {f : Edge → ℤˣ}
    (c : ∀ y : Λ, Fin (localDim (signTheory false) y)) {y : Λ} (h : IsTrivialAt f y) :
    flipped f c y = c y := by
  have key : ∀ (y : Site) (s : SiteState (signTheory false) y), IsTrivialAt f y →
      siteFlip f y s = s := by
    rintro (e | x) s h
    · change (show ℤˣ from s) * f e = s
      rw [show f e = 1 from h, mul_one]
    · obtain ⟨hE, -, -⟩ := orderedEnds_spec (decide (x.1.2.2 = 0))
        ⟨x.2, x.2.isLt.trans_eq (nodeTotal_eq x.1).symm⟩
      have h' : ∀ e ∈ exampleLattice.ends x, f (endEdge x e) = 1 := h
      rw [ends_exampleLattice, hE] at h'
      refine (sst_congr ?_ ?_).trans (eq_sst s).symm
      · rw [(semionState_labels f x).1, h' _ (by split_ifs <;> simp)]
        exact mul_one _
      · rw [(semionState_labels f x).2, h' _ (by split_ifs <;> simp)]
        exact mul_one _
  simp only [flipped, key _ _ h]
  erw [Equiv.apply_symm_apply]

/-- Flipping the configuration of a labelling multiplies the labelling. -/
theorem flipped_toricConfig (f lab : Edge → ℤˣ) (y : Λ) :
    flipped f (toricConfig lab Λ) y = toricConfig (lab * f) Λ y := by
  obtain ⟨e | x, hy⟩ := y
  · simp only [flipped, toricConfig, semionConfig]
    erw [Equiv.symm_apply_apply]
    rfl
  · simp only [flipped, toricConfig, semionConfig]
    erw [Equiv.symm_apply_apply]
    refine congrArg _ ((sst_congr ?_ ?_).trans (eq_sst (semionState (lab * f) x)).symm)
    · rw [(semionState_labels (lab * f) x).1, (semionState_labels lab x).1,
        (semionState_labels f x).1]
      rfl
    · rw [(semionState_labels (lab * f) x).2, (semionState_labels lab x).2,
        (semionState_labels f x).2]
      rfl

/-- A flip read on a part of the volume. -/
theorem flipped_restrict (h : X ⊆ Λ) (f : Edge → ℤˣ)
    (c : ∀ y : Λ, Fin (localDim (signTheory false) y)) :
    (fun y : X => flipped f c ⟨y, h y.2⟩) = flipped f fun y : X => c ⟨y, h y.2⟩ :=
  rfl

/-! ### The operators -/

/-- The operator that flips configurations by a labelling. -/
noncomputable def flipOp (f : Edge → ℤˣ) (Λ : Finset Site) :
    VolumeOp (localDim (signTheory false)) Λ :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun u v => if u = flipped f v then 1 else 0)

/-- The entries of a flip. -/
theorem opMatrix_flipOp (f : Edge → ℤˣ) (u v : ∀ y : Λ, Fin (localDim (signTheory false) y)) :
    opMatrix (flipOp f Λ) u v = if u = flipped f v then 1 else 0 := by
  simp [opMatrix, flipOp]

/-- After a flip the columns are permuted, before it the rows. -/
theorem opMatrix_mul_flipOp (f : Edge → ℤˣ) (t : VolumeOp (localDim (signTheory false)) Λ)
    (u v : ∀ y : Λ, Fin (localDim (signTheory false) y)) :
    opMatrix (t * flipOp f Λ) u v = opMatrix t u (flipped f v) ∧
      opMatrix (flipOp f Λ * t) u v = opMatrix t (flipped f u) v := by
  classical
  have hmul : ∀ a b : VolumeOp (localDim (signTheory false)) Λ,
      opMatrix (a * b) = opMatrix a * opMatrix b := map_mul _
  refine ⟨?_, ?_⟩ <;> rw [hmul, Matrix.mul_apply]
  · simp [opMatrix_flipOp]
  · rw [Finset.sum_eq_single (flipped f u)]
    · simp [opMatrix_flipOp, flipped_flipped]
    · intro w _ hw
      rw [opMatrix_flipOp, if_neg fun h => hw (by rw [h, flipped_flipped]), zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- The product of two flips is the flip by the product. -/
theorem flipOp_mul (f g : Edge → ℤˣ) : flipOp f Λ * flipOp g Λ = flipOp (f * g) Λ := by
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [(opMatrix_mul_flipOp g _ u v).1, opMatrix_flipOp, opMatrix_flipOp, flipped_mul]

/-- The flip by no sign is the unit. -/
theorem flipOp_one : flipOp 1 Λ = 1 := by
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [opMatrix_flipOp, flipped_one, show opMatrix (1 : VolumeOp (localDim (signTheory false)) Λ) = 1
    from map_one _, Matrix.one_apply]

/-- A flip is a self-adjoint involution. -/
theorem flipOp_involution (f : Edge → ℤˣ) :
    flipOp f Λ * flipOp f Λ = 1 ∧ star (flipOp f Λ) = flipOp f Λ := by
  refine ⟨by rw [flipOp_mul, show f * f = 1 from funext fun e => Int.units_mul_self _, flipOp_one],
    ?_⟩
  simp only [flipOp, ← map_star]
  refine congrArg _ (Matrix.ext fun u v => ?_)
  simp only [Matrix.star_apply, Matrix.of_apply, apply_ite star, star_one, star_zero]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl <;> rw [h, flipped_flipped]

/-- A flip commutes with an operator whose entries it keeps. -/
theorem commute_flipOp {f : Edge → ℤˣ} {t : VolumeOp (localDim (signTheory false)) Λ}
    (h : ∀ u v, opMatrix t (flipped f u) (flipped f v) = opMatrix t u v) :
    Commute (flipOp f Λ) t := by
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [(opMatrix_mul_flipOp f t u v).2, (opMatrix_mul_flipOp f t u v).1, ← h u (flipped f v),
    flipped_flipped]

/-- Away from the signs of a labelling every operator commutes with its flip. -/
theorem commute_flipOp_includeOp {f : Edge → ℤˣ} (h : X ⊆ Λ) (hf : ∀ y ∈ X, IsTrivialAt f y)
    (t : VolumeOp (localDim (signTheory false)) X) : Commute (flipOp f Λ) (includeOp h t) := by
  classical
  refine commute_flipOp fun u v => ?_
  rw [opMatrix_includeOp, opMatrix_includeOp]
  have hr : ∀ c : ∀ y : Λ, Fin (localDim (signTheory false) y),
      (fun y : X => flipped f c ⟨y, h y.2⟩) = fun y : X => c ⟨y, h y.2⟩ := fun c =>
    funext fun y => flipped_apply_of_isTrivialAt c (y := ⟨(y : Site), h y.2⟩) (hf _ y.2)
  rw [hr, hr]
  refine if_congr ⟨fun hh i hi => ?_, fun hh i hi => ?_⟩ rfl rfl
  · have hc : ∀ c : ∀ y : Λ, Fin (localDim (signTheory false) y),
        Fintype.equivFin _ (siteFlip f i ((Fintype.equivFin _).symm (flipped f c i))) = c i :=
      fun c => congrFun (flipped_flipped f c) i
    rw [← hc u, hh i hi, hc v]
  · exact congrArg (fun z => Fintype.equivFin _ (siteFlip f i ((Fintype.equivFin _).symm z)))
      (hh i hi)

/-- A volume beyond the signs of a labelling does not change its flip. -/
theorem includeOp_flipOp {f : Edge → ℤˣ} (h : X ⊆ Λ)
    (hf : ∀ y : Λ, (y : Site) ∉ X → IsTrivialAt f y) :
    includeOp h (flipOp f X) = flipOp f Λ := by
  classical
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [opMatrix_includeOp, opMatrix_flipOp, opMatrix_flipOp, ← flipped_restrict h, ← ite_and]
  refine if_congr ⟨fun ⟨h₁, h₂⟩ => funext fun y => ?_, fun h' => ?_⟩ rfl rfl
  · by_cases hy : (y : Site) ∈ X
    · exact congrFun h₂ ⟨y, hy⟩
    · rw [h₁ y hy, flipped_apply_of_isTrivialAt v (hf y hy)]
  · exact ⟨fun y hy => by rw [h', flipped_apply_of_isTrivialAt v (hf y hy)], by rw [h']⟩

/-! ### Flips and the terms -/

/-- A flip keeps the labels but for its signs. -/
theorem labelling_flipped (f : Edge → ℤˣ) (c : ∀ y : Λ, Fin (localDim (signTheory false) y))
    {e : Edge} (he : Sum.inl e ∈ Λ) : labelling (flipped f c) e = labelling c e * f e := by
  simp only [labelling, flowLabel, dif_pos he, stateOn, flipped]
  erw [Equiv.symm_apply_apply]
  rfl

/-- The flip of a configuration admissible at a node is admissible there exactly where the
labelling is closed. -/
theorem isAdmissibleAt_flipped {x : Node} (hX : nodeSites exampleLattice x ⊆ Λ) (f : Edge → ℤˣ)
    {c : ∀ y : Λ, Fin (localDim (signTheory false) y)}
    (hc : IsAdmissibleAt exampleLattice (signTheory false) c x) :
    IsAdmissibleAt exampleLattice (signTheory false) (flipped f c) x ↔ IsClosedAt f x := by
  classical
  have hclosed := isClosedAt_labelling hX hc
  have heq : ∀ s (hs : s ∈ nodeSites exampleLattice x),
      c ⟨s, hX hs⟩ = toricConfig (labelling c) Λ ⟨s, hX hs⟩ := by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs'
    · have hst := stateOn_node_eq c (labelling c) hX hc hclosed fun _ _ => rfl
      rw [nodeState, dif_pos (hX hs), nodeState, dif_pos (hX hs)] at hst
      exact (Fintype.equivFin _).symm.injective (Option.some.inj hst)
    · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hs'
      exact apply_eq_of_flowLabel_eq (S := exampleLattice) (hX hs)
        (flowLabel_toricConfig (labelling c) _ (hX hs)).symm
  rw [isAdmissibleAt_congr hX hX fun s hs => show flipped f c ⟨s, hX hs⟩ =
      toricConfig (labelling c * f) Λ ⟨s, hX hs⟩ by
    rw [← flipped_toricConfig]
    exact congrArg (fun z => Fintype.equivFin _ (siteFlip f s ((Fintype.equivFin _).symm z)))
      (heq s hs), isAdmissibleAt_toricConfig _ x hX]
  simp only [IsClosedAt, Pi.mul_apply, Finset.prod_mul_distrib] at hclosed ⊢
  rw [hclosed, one_mul]

/-- Where a labelling is closed, its flip keeps admissibility. -/
theorem isAdmissibleAt_flipped_iff {x : Node} (hX : nodeSites exampleLattice x ⊆ Λ)
    {f : Edge → ℤˣ} (hf : IsClosedAt f x) (c : ∀ y : Λ, Fin (localDim (signTheory false) y)) :
    IsAdmissibleAt exampleLattice (signTheory false) (flipped f c) x ↔
      IsAdmissibleAt exampleLattice (signTheory false) c x :=
  ⟨fun h => flipped_flipped f c ▸ (isAdmissibleAt_flipped hX f h).2 hf,
    fun h => (isAdmissibleAt_flipped hX f h).2 hf⟩

/-- The entries of a vertex term in a volume. -/
theorem opMatrix_includeOp_vertexTerm_toric {x : Node} (hX : nodeSites exampleLattice x ⊆ Λ)
    (u v : ∀ y : Λ, Fin (localDim (signTheory false) y)) :
    (IsAdmissibleAt exampleLattice (signTheory false) v x → u = v →
      opMatrix (includeOp hX (vertexTerm exampleLattice (signTheory false) x)) u v = 1) ∧
    (¬(IsAdmissibleAt exampleLattice (signTheory false) v x ∧ u = v) →
      opMatrix (includeOp hX (vertexTerm exampleLattice (signTheory false) x)) u v = 0) := by
  classical
  have hr := isAdmissibleAt_restrict hX (c := v) (x := x) subset_rfl
  have hentry : ∀ a b, opMatrix (vertexTerm exampleLattice (signTheory false) x) a b =
      if a = b then (if IsAdmissibleAt exampleLattice (signTheory false) b x then 1 else 0)
      else 0 := fun a b => by
    rw [opMatrix, vertexTerm, StarAlgEquiv.symm_apply_apply, Matrix.diagonal_apply]
    split_ifs with h h' <;> subst_vars <;> simp_all
  refine ⟨fun hv huv => ?_, fun h => ?_⟩
  · subst huv
    rw [opMatrix_includeOp, if_pos fun _ _ => rfl, hentry, if_pos rfl, if_pos (hr.2 hv)]
  · rw [opMatrix_includeOp, hentry]
    split_ifs with h₁ h₂ h₃ <;> try rfl
    refine absurd ⟨hr.1 h₃, funext fun y => ?_⟩ h
    by_cases hy : (y : Site) ∈ nodeSites exampleLattice x
    · exact congrFun h₂ ⟨y, hy⟩
    · exact h₁ y hy

/-- A flip commutes with the vertex term of a node where it is closed. -/
theorem commute_flipOp_vertexTerm {x : Node} (hX : nodeSites exampleLattice x ⊆ Λ)
    {f : Edge → ℤˣ} (hf : IsClosedAt f x) :
    Commute (flipOp f Λ) (includeOp hX (vertexTerm exampleLattice (signTheory false) x)) := by
  refine commute_flipOp fun u v => ?_
  have hinj : flipped f u = flipped f v ↔ u = v :=
    ⟨fun h => by simpa [flipped_flipped] using congrArg (flipped f) h, congrArg _⟩
  by_cases h : IsAdmissibleAt exampleLattice (signTheory false) v x ∧ u = v
  · rw [(opMatrix_includeOp_vertexTerm_toric hX _ _).1 h.1 h.2,
      (opMatrix_includeOp_vertexTerm_toric hX _ _).1
        ((isAdmissibleAt_flipped_iff hX hf v).2 h.1) (hinj.2 h.2)]
  · rw [(opMatrix_includeOp_vertexTerm_toric hX _ _).2 h,
      (opMatrix_includeOp_vertexTerm_toric hX _ _).2 fun h' =>
        h ⟨(isAdmissibleAt_flipped_iff hX hf v).1 h'.1, hinj.1 h'.2⟩]

/-- Where a labelling is open its flip takes the vertex term to one orthogonal to it. -/
theorem flipOp_vertexTerm_flipOp {x : Node} (hX : nodeSites exampleLattice x ⊆ Λ)
    {f : Edge → ℤˣ} (hf : ¬ IsClosedAt f x) :
    flipOp f Λ * includeOp hX (vertexTerm exampleLattice (signTheory false) x) * flipOp f Λ *
      includeOp hX (vertexTerm exampleLattice (signTheory false) x) = 0 := by
  classical
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  have hmul : ∀ a b : VolumeOp (localDim (signTheory false)) Λ,
      opMatrix (a * b) = opMatrix a * opMatrix b := map_mul _
  rw [hmul, Matrix.mul_apply, show opMatrix (0 : VolumeOp (localDim (signTheory false)) Λ) = 0
    from map_zero _]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases h : IsAdmissibleAt exampleLattice (signTheory false) v x ∧ w = v
  · obtain ⟨hv, rfl⟩ := h
    rw [(opMatrix_mul_flipOp f _ u w).1, (opMatrix_mul_flipOp f _ u _).2,
      (opMatrix_includeOp_vertexTerm_toric hX _ _).2
        (fun h => hf ((isAdmissibleAt_flipped hX f hv).1 h.1)), zero_mul]
  · rw [(opMatrix_includeOp_vertexTerm_toric hX w v).2 h, mul_zero]

/-- A loop has no sign at the sites off its plaquette. -/
theorem isTrivialAt_loopFlip (P : Plaquette) (t : ℤˣ) {y : Site}
    (hy : y ∉ plaquetteSites exampleLattice P) : IsTrivialAt (loopFlip P t) y := by
  rcases y with e | x
  · exact loopFlip_eq_one P t hy
  · exact fun e he => if_neg fun ⟨i, hi⟩ => hy <| by
      rcases eq_visit_of_endEdge_eq P he hi with ⟨hx, -⟩ | ⟨hx, -⟩ <;>
        exact Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _,
          Finset.mem_insert.2 (Or.inl (congrArg Sum.inr hx))⟩

/-- On a configuration admissible on a loop the flip of the loop is that of the configuration. -/
theorem flipConfig_eq_flipped {P : Plaquette} (hP : plaquetteSites exampleLattice P ⊆ Λ)
    {c : ∀ y : Λ, Fin (localDim (signTheory false) y)} (hc : IsAdmissibleOn P c) (t : ℤˣ) :
    flipConfig P t c = flipped (loopFlip P t) c := by
  obtain ⟨-, heq⟩ := eq_toricConfig_of_isAdmissibleOn hP hc
  funext y
  by_cases hy : (y : Site) ∈ plaquetteSites exampleLattice P
  · rw [flipConfig_of_mem c hy, ← flipped_toricConfig]
    exact congrArg (fun z => Fintype.equivFin _ (siteFlip _ y.1 ((Fintype.equivFin _).symm z)))
      (heq y hy).symm
  · rw [flipConfig_of_not_mem c hy, flipped_apply_of_isTrivialAt c (isTrivialAt_loopFlip P t hy)]

/-- A flip commutes with a plaquette term where it is closed at all nodes of the loop. -/
theorem commute_flipOp_plaquetteTerm {P : Plaquette} (hP : plaquetteSites exampleLattice P ⊆ Λ)
    {f : Edge → ℤˣ} (hf : ∀ i, IsClosedAt f (visit exampleLattice P i).node) :
    Commute (flipOp f Λ) (includeOp hP
      (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P)) := by
  classical
  refine commute_flipOp fun u v => ?_
  rw [opMatrix_includeOp_plaquetteTerm_toric, opMatrix_includeOp_plaquetteTerm_toric]
  have hadm : IsAdmissibleOn P (flipped f v) ↔ IsAdmissibleOn P v := forall_congr' fun i =>
    isAdmissibleAt_flipped_iff ((nodeSites_visit_subset P i).trans hP) (hf i) v
  by_cases hv : IsAdmissibleOn P v
  · rw [if_pos hv, if_pos (hadm.2 hv)]
    refine congrArg _ (Finset.sum_congr rfl fun t _ => if_congr ?_ rfl rfl)
    rw [flipConfig_eq_flipped hP hv, flipConfig_eq_flipped hP (hadm.2 hv), ← flipped_mul,
      mul_comm, flipped_mul]
    exact ⟨fun h => by simpa [flipped_flipped] using congrArg (flipped f) h, congrArg _⟩
  · rw [if_neg hv, if_neg fun h => hv (hadm.1 h)]

/-- A plaquette term absorbs the flip of its loop. -/
theorem plaquetteTerm_mul_flipOp {P : Plaquette} (hP : plaquetteSites exampleLattice P ⊆ Λ) :
    includeOp hP (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P) *
        flipOp (loopFlip P (-1)) Λ =
      includeOp hP (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P) := by
  classical
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [(opMatrix_mul_flipOp _ _ u v).1, opMatrix_includeOp_plaquetteTerm_toric,
    opMatrix_includeOp_plaquetteTerm_toric]
  have hadm : IsAdmissibleOn P (flipped (loopFlip P (-1)) v) ↔ IsAdmissibleOn P v :=
    forall_congr' fun i => isAdmissibleAt_flipped_iff ((nodeSites_visit_subset P i).trans hP)
      (prod_loopFlip P _ _) v
  by_cases hv : IsAdmissibleOn P v
  · rw [if_pos hv, if_pos (hadm.2 hv)]
    simp only [flipConfig_eq_flipped hP hv, flipConfig_eq_flipped hP (hadm.2 hv), ← flipped_mul,
      ← loopFlip_mul]
    exact congrArg _ (Equiv.sum_comp (Equiv.mulRight (-1 : ℤˣ)) fun t =>
      if u = flipped (loopFlip P t) v then (1 : ℂ) else 0)
  · rw [if_neg hv, if_neg fun h => hv (hadm.1 h)]

/-! ### Ground states -/

variable {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim (signTheory false)) X →⋆ₐ[ℂ] A}

/-- A state with value one at the plaquette terms does not see a product of their loops. -/
theorem apply_flipOp_conj (hι : IsQuasiLocalAlgebra (localDim (signTheory false)) ι)
    {ω : A →ₗ[ℂ] ℂ} (hω : CStarAlgebra.IsState ω)
    (hP : ∀ P, ω (ι _ (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P)) = 1)
    (F : Finset Plaquette) (hF : ∀ P ∈ F, plaquetteSites exampleLattice P ⊆ Λ) (a : A) :
    ω (ι Λ (flipOp (∏ P ∈ F, loopFlip P (-1)) Λ) * a *
      ι Λ (flipOp (∏ P ∈ F, loopFlip P (-1)) Λ)) = ω a := by
  classical
  induction F using Finset.induction_on generalizing a with
  | empty => simp [flipOp_one]
  | insert P F hPF ih =>
    have hsub := hF P (Finset.mem_insert_self P F)
    set B := ι Λ (includeOp hsub
      (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P)) with hB
    set G := ι Λ (flipOp (loopFlip P (-1)) Λ) with hG
    set H := ι Λ (flipOp (∏ Q ∈ F, loopFlip Q (-1)) Λ) with hH
    have hproj : IsStarProjection B := by
      rw [hB, hι.apply_includeOp]
      exact (isStarProjection_plaquetteTerm _ _ _ P).map (ι _)
    have h1 : ω B = 1 := by rw [hB, hι.apply_includeOp]; exact hP P
    have hBG : B * G = B := by rw [hB, hG, ← map_mul, plaquetteTerm_mul_flipOp]
    have hGB : G * B = B := by
      have h := congrArg star hBG
      rwa [star_mul, hproj.isSelfAdjoint.star_eq, hG, ← map_star, (flipOp_involution _).2] at h
    have key : ∀ x, ω (G * x * G) = ω x := fun x => by
      rw [← (hω.apply_compress hproj h1 _).1, ← (hω.apply_compress hproj h1 _).2,
        show B * (G * x * G) * B = B * G * x * (G * B) by simp only [mul_assoc], hBG, hGB,
        mul_assoc B x B, (hω.apply_compress hproj h1 _).1, (hω.apply_compress hproj h1 _).2]
    rw [Finset.prod_insert hPF, ← flipOp_mul, map_mul (ι Λ)]
    have hc : G * H = H * G := by rw [hG, hH, ← map_mul, ← map_mul, flipOp_mul, flipOp_mul, mul_comm]
    rw [← hG, ← hH, show G * H * a * (G * H) = G * (H * a * H) * G by
      rw [hc]; simp only [mul_assoc]; rw [← mul_assoc H G, ← hc, mul_assoc], key,
      ih (fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ))]

/-! ### The straight string -/

/-- The sign `-1` on the straight string of length `N` from the origin along the first axis: its
edges and, at the vertices between, the first pieces of the segments. -/
def pathFlip (N : ℕ) : Edge → ℤˣ
  | Sum.inl e =>
    if e.2 = 0 ∧ e.1.2.1 = 0 ∧ e.1.2.2 = 0 ∧ 0 ≤ e.1.1 ∧ e.1.1 < N then -1 else 1
  | Sum.inr e =>
    if (e.2 : ℕ) = 0 ∧ e.1.2.1 = 0 ∧ e.1.2.2 = 0 ∧ 0 < e.1.1 ∧ e.1.1 < N then -1 else 1

/-- The string signs only sites on its points. -/
theorem isTrivialAt_pathFlip {N : ℕ} {y : Site}
    (h : ∀ i : ℕ, i ≤ N → sitePoint y ≠ ((i : ℤ), 0, 0)) : IsTrivialAt (pathFlip N) y := by
  have key : ∀ a b : ℤ, ∀ c : ℕ, b = 0 → c = 0 → 0 ≤ a → a ≤ N → sitePoint y ≠ (a, b, c) := by
    rintro a b c rfl rfl h0 hN
    lift a to ℕ using h0
    exact h a (by exact_mod_cast hN)
  rcases y with (⟨⟨a, b, c⟩, d⟩ | ⟨⟨a, b, c⟩, d⟩) | ⟨⟨a, b, c⟩, q⟩
  · exact if_neg fun ⟨_, hb, hc, h0, hN⟩ => key a b c hb hc h0 hN.le rfl
  · exact if_neg fun ⟨_, hb, hc, h0, hN⟩ => key a b c hb hc h0.le hN.le rfl
  · rintro (⟨d, _ | _⟩ | t) - <;> refine if_neg ?_
    · rintro ⟨rfl, hb, hc, h0, hN⟩
      simp at hb hc h0 hN
      exact key a b c hb hc (by omega) (by omega) rfl
    · exact fun ⟨_, hb, hc, h0, hN⟩ => key a b c hb hc h0 hN.le rfl
    · exact fun ⟨_, hb, hc, h0, hN⟩ => key a b c hb hc h0.le hN.le rfl

/-- The string is closed at all nodes but the two at which it ends, and open at these. -/
theorem isClosedAt_pathFlip {N : ℕ} (hN : 0 < N) (x : Node) :
    IsClosedAt (pathFlip N) x ↔
      ¬(x.1 = (0, 0, 0) ∧ (x.2 : ℕ) = 1) ∧ ¬(x.1 = ((N : ℤ), 0, 0) ∧ (x.2 : ℕ) = 0) := by
  classical
  obtain ⟨⟨a, b, c⟩, q, hq⟩ := x
  unfold IsClosedAt
  by_cases hbc : b = 0 ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := hbc
    have hq3 : q < 3 := hq
    have he : exampleLattice.ends ⟨((a, 0, 0) : Point), q, hq⟩ = intEnds ![1, 2, 3] true q :=
      ends_exampleLattice _
    rw [he]
    interval_cases q
    · rw [show intEnds ![1, 2, 3] true 0 =
        {Sum.inl (0, false), Sum.inl (1, false), Sum.inr true} by decide +kernel]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        reduceCtorEq, Prod.mk.injEq, Fin.reduceEq, false_and, or_self, not_false_eq_true,
        Finset.prod_singleton, pathFlip, endEdge]
      simp [nodeCount]
      split_ifs <;> simp <;> omega
    · rw [show intEnds ![1, 2, 3] true 1 =
        {Sum.inl (0, true), Sum.inr true, Sum.inr false} by decide +kernel]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
        reduceCtorEq, Bool.true_eq_false, or_self, not_false_eq_true,
        Finset.prod_singleton, pathFlip, endEdge]
      simp [nodeCount]
      split_ifs <;> simp <;> omega
    · rw [show intEnds ![1, 2, 3] true 2 =
        {Sum.inl (1, true), Sum.inl (2, true), Sum.inr false} by decide +kernel]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        reduceCtorEq, Prod.mk.injEq, Fin.reduceEq, false_and, or_self, not_false_eq_true,
        Finset.prod_singleton, pathFlip, endEdge]
      simp [nodeCount]
  · refine iff_of_true (Finset.prod_eq_one fun e he => isTrivialAt_pathFlip
      (y := Sum.inr ⟨((a, b, c) : Point), q, hq⟩) (fun i _ h => hbc ?_) e he) ?_
    · simp only [sitePoint, Prod.mk.injEq] at h
      exact ⟨h.2.1, h.2.2⟩
    · simp only [Prod.mk.injEq]
      tauto

/-! ### Pushing the string off a window -/

/-- The edges of the loop of a square of the boundary plane. -/
theorem exists_forth_eq_iff (i j : ℤ) (e : Edge) :
    (∃ k, e = endEdge (visit exampleLattice ((i, j, 0), 2) k).node
        (visit exampleLattice ((i, j, 0), 2) k).forth) ↔
      e = Sum.inl ((i, j, 0), 0) ∨ e = Sum.inl ((i, j + 1, 0), 0) ∨ e = Sum.inl ((i, j, 0), 1) ∨
      e = Sum.inl ((i + 1, j, 0), 1) ∨ e = Sum.inr ⟨(i, j, 0), ⟨1, Nat.one_lt_succ_succ 0⟩⟩ ∨
      e = Sum.inr ⟨(i + 1, j, 0), ⟨0, Nat.zero_lt_two⟩⟩ ∨
      e = Sum.inr ⟨(i + 1, j, 0), ⟨1, Nat.one_lt_succ_succ 0⟩⟩ ∨
      e = Sum.inr ⟨(i, j + 1, 0), ⟨0, Nat.zero_lt_two⟩⟩ := by
  have h : (∃ k, e = endEdge (visit exampleLattice ((i, j, 0), 2) k).node
      (visit exampleLattice ((i, j, 0), 2) k).forth) ↔
      e ∈ ((exampleLattice.visits ((i, j, 0), 2)).map fun v => endEdge v.node v.forth) := by
    rw [List.mem_map]
    exact ⟨fun ⟨k, hk⟩ => ⟨_, List.get_mem _ k, hk.symm⟩, fun ⟨v, hv, he⟩ => by
      obtain ⟨k, hk⟩ := List.mem_iff_get.1 hv
      exact ⟨k, he.symm.trans (congrArg (fun v : Visit => endEdge v.node v.forth) hk.symm)⟩⟩
  rw [h, show exampleLattice.visits ((i, j, 0), 2) =
    (intVisits ![1, 2, 3] ((i, j, 0), 2)).map IntVisit.toVisit from visits_latticeAlong _,
    List.map_map]
  have hn : ∀ d : Fin 3 × Bool, intNodeOf ![1, 2, 3] true d =
      if d = (1, true) ∨ d = (2, true) then 2 else if d = (0, true) then 1 else 0 := by
    decide +kernel
  simp only [intVisits, HalfSpaceLattice.step, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, Fin.reduceEq, if_true, if_false]
  simp only [intCorner, decide_true, hn, Prod.mk.injEq, Fin.reduceEq, and_true, and_false,
    Bool.false_eq_true, or_self, or_false, if_true, if_false, Nat.reduceSub, Nat.reduceAdd,
    Nat.reduceLeDiff]
  simp (config := {decide := true}) only [List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, if_true, if_false, Function.comp, IntVisit.toVisit,
    endEdge, Nat.reduceSub, Nat.reduceAdd]
  simp only [List.mem_cons, List.not_mem_nil, or_false, add_sub_cancel_right]
  simp only [nodeCount, if_true, Nat.reduceSub, show min (min 2 2 - 1) 1 = 1 from rfl,
    show min (min 0 2) 1 = 0 from rfl, show min (min 1 2) 1 = 1 from rfl,
    show min (min 1 2 - 1) 1 = 0 from rfl]
  have perm : ∀ a b c d f g h k : Prop,
      (a ∨ b ∨ c ∨ d ∨ f ∨ g ∨ h ∨ k) ↔ (b ∨ g ∨ k ∨ f ∨ a ∨ c ∨ d ∨ h) := by
    intros
    simp only [or_comm, or_left_comm]
  exact perm _ _ _ _ _ _ _ _

/-- The product over squares of a sign at two of them. -/
theorem prod_ite_pair {α : Type*} [DecidableEq α] (R : Finset α) (p : α → Prop) [DecidablePred p]
    {s t : α} (hst : s ≠ t) (hp : ∀ q, p q ↔ q = s ∨ q = t) :
    ∏ q ∈ R, (if p q then (-1 : ℤˣ) else 1) =
      (if s ∈ R then -1 else 1) * (if t ∈ R then -1 else 1) := by
  have h : ∀ q, (if p q then (-1 : ℤˣ) else 1) =
      (if q = s then -1 else 1) * (if q = t then -1 else 1) := fun q => by
    simp only [hp q]
    by_cases h₁ : q = s <;> by_cases h₂ : q = t <;> simp_all
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq']

/-- Pieces at one height are told apart by their coordinates. -/
theorem piece_eq_iff {x y x' y' : ℤ} {c : ℕ} {k : Fin (nodeCount (x, y, c) - 1)}
    {k' : Fin (nodeCount (x', y', c) - 1)} :
    (Sum.inr ⟨(x, y, c), k⟩ : Edge) = Sum.inr ⟨(x', y', c), k'⟩ ↔
      x = x' ∧ y = y' ∧ (k : ℕ) = k' := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
  · cases h
    exact ⟨rfl, rfl, rfl⟩
  · subst h₁ h₂
    rw [Fin.ext h₃]

/-- The string pushed off a window by the loops of a rectangle below it has no sign in the
window. -/
theorem exists_deformed_path (N : ℕ) {A B h : ℤ} (hA : 0 ≤ A) (hB : B ≤ N) :
    ∃ F : Finset Plaquette, ∀ y : Site, A < (sitePoint y).1 → (sitePoint y).1 < B →
      (sitePoint y).2.1 < h → IsTrivialAt (pathFlip N * ∏ P ∈ F, loopFlip P (-1)) y := by
  classical
  set R : Finset (ℤ × ℤ) := Finset.Ico A B ×ˢ Finset.Ico 0 h with hR
  let sq : ℤ × ℤ ↪ Plaquette := ⟨fun q => ((q.1, q.2, 0), 2), fun q q' e => by
    simp only [Prod.mk.injEq, and_true] at e
    exact Prod.ext e.1 e.2⟩
  refine ⟨R.map sq, ?_⟩
  have hval : ∀ e, (∏ P ∈ R.map sq, loopFlip P (-1)) e = ∏ q ∈ R,
      if e = Sum.inl ((q.1, q.2, 0), 0) ∨ e = Sum.inl ((q.1, q.2 + 1, 0), 0) ∨
        e = Sum.inl ((q.1, q.2, 0), 1) ∨ e = Sum.inl ((q.1 + 1, q.2, 0), 1) ∨
        e = Sum.inr ⟨(q.1, q.2, 0), ⟨1, Nat.one_lt_succ_succ 0⟩⟩ ∨
        e = Sum.inr ⟨(q.1 + 1, q.2, 0), ⟨0, Nat.zero_lt_two⟩⟩ ∨
        e = Sum.inr ⟨(q.1 + 1, q.2, 0), ⟨1, Nat.one_lt_succ_succ 0⟩⟩ ∨
        e = Sum.inr ⟨(q.1, q.2 + 1, 0), ⟨0, Nat.zero_lt_two⟩⟩ then -1 else 1 := fun e => by
    rw [Finset.prod_map, Finset.prod_apply]
    exact Finset.prod_congr rfl fun q _ => if_congr (exists_forth_eq_iff q.1 q.2 e) rfl rfl
  have hedge : ∀ (a b : ℤ) (c : ℕ) (d : Fin 3),
      A ≤ a → (d ≠ 0 → A < a) → a < B → b < h →
      (pathFlip N * ∏ P ∈ R.map sq, loopFlip P (-1)) (Sum.inl ((a, b, c), d)) = 1 := by
    intro a b c d ha ha' hb hbh
    rw [Pi.mul_apply, hval]
    simp only [pathFlip, Sum.inl.injEq, reduceCtorEq, Prod.mk.injEq, or_false]
    by_cases hc : c = 0
    · subst hc
      fin_cases d
      · rw [prod_ite_pair R _ (s := (a, b)) (t := (a, b - 1)) (by simp; omega) (fun q => by
          simp [Prod.ext_iff]; omega)]
        simp [hR]
        split_ifs <;> simp <;> omega
      · rw [prod_ite_pair R _ (s := (a, b)) (t := (a - 1, b)) (by simp; omega) (fun q => by
          simp [Prod.ext_iff]; omega)]
        have := ha' (by decide)
        simp [hR]
        split_ifs <;> simp <;> omega
      · simp
    · rw [Finset.prod_eq_one fun q _ => by simp [hc]]
      simp [hc]
  have hpiece : ∀ (p : Point) (k : Fin (nodeCount p - 1)), A < p.1 → p.1 < B → p.2.1 < h →
      (pathFlip N * ∏ P ∈ R.map sq, loopFlip P (-1)) (Sum.inr ⟨p, k⟩) = 1 := by
    rintro ⟨a, b, c⟩ ⟨k, hk⟩ ha hb hbh
    rw [Pi.mul_apply, hval]
    by_cases hc : c = 0
    · subst hc
      have hk' : k < 2 := hk
      interval_cases k
      · rw [prod_ite_pair R _ (s := (a - 1, b)) (t := (a, b - 1)) (by simp) (fun q => by
          simp only [piece_eq_iff, reduceCtorEq, false_or]; simp [Prod.ext_iff]; omega)]
        simp [pathFlip, hR] at *
        split_ifs <;> simp <;> omega
      · rw [prod_ite_pair R _ (s := (a, b)) (t := (a - 1, b)) (by simp; omega) (fun q => by
          simp only [piece_eq_iff, reduceCtorEq, false_or]; simp [Prod.ext_iff]; omega)]
        simp [pathFlip, hR] at *
        split_ifs <;> simp <;> omega
    · rw [Finset.prod_eq_one fun q _ => by simp [hc, Sigma.ext_iff]]
      simp [pathFlip, hc]
  rintro ((⟨⟨a, b, c⟩, d⟩ | ⟨p, k⟩) | ⟨⟨a, b, c⟩, q⟩) ha hb hbh
  · exact hedge a b c d (le_of_lt ha) (fun _ => ha) hb hbh
  · exact hpiece p k ha hb hbh
  · rintro (⟨d, _ | _⟩ | t) -
    · change A < a at ha
      change a < B at hb
      change b < h at hbh
      refine hedge _ _ _ d ?_ (fun hd => ?_) ?_ ?_ <;> simp only <;> split_ifs <;> omega
    · exact hedge a b c d (le_of_lt ha) (fun _ => ha) hb hbh
    · exact hpiece (a, b, c) _ ha hb hbh

/-! ### Charges -/

/-- The product over the ends at finitely many nodes of the labels there. -/
noncomputable def charge (C : Finset Node) (lab : Edge → ℤˣ) : ℤˣ :=
  ∏ x ∈ C, ∏ e ∈ exampleLattice.ends x, lab (endEdge x e)

/-- Charges multiply. -/
theorem charge_mul (C : Finset Node) (l l' : Edge → ℤˣ) :
    charge C (l * l') = charge C l * charge C l' := by
  simp only [charge, Pi.mul_apply, Finset.prod_mul_distrib]

/-- The charge of the nodes over a set of vertices does not see signs on edges within it. -/
theorem charge_eq_one_of_inner {Q : Finset Point} {δ : Edge → ℤˣ}
    (h : ∀ e, δ e ≠ 1 → sitePoint (Sum.inl e) ∈ Q ∧
      ∀ d, HalfSpaceLattice.step (sitePoint (Sum.inl e)) d ∈ Q) :
    charge (Q.sigma fun _ => Finset.univ) δ = 1 := by
  classical
  rw [charge, Finset.prod_sigma']
  set S := (Q.sigma fun _ => Finset.univ).sigma fun x => exampleLattice.ends x with hS
  have hex : ∀ (s : Bool) (e : Edge), δ e ≠ 1 →
      ∃ a ∈ S, endEdge a.1 a.2 = e ∧ End.sense a.2 = s := by
    intro s e he
    obtain ⟨h₀, h₁⟩ := h e he
    have hmem : ∀ (x : Node) (t : End), x.1 ∈ Q → exampleLattice.IsEndAt x t →
        (⟨x, t⟩ : Σ _ : Node, End) ∈ S := fun x t hx ht => by
      simp only [hS, Finset.mem_sigma, Finset.mem_univ, and_true, HalfSpaceLattice.ends,
        Finset.mem_filter, true_and]
      exact ⟨hx, ht⟩
    rcases e with ⟨⟨a, b, c⟩, i⟩ | ⟨p, k⟩ <;> cases s
    · refine ⟨⟨⟨HalfSpaceLattice.step (a, b, c) i,
        exampleLattice.nodeOf _ (i, false)⟩, Sum.inl (i, false)⟩,
        hmem _ _ (h₁ i) ⟨?_, rfl⟩, ?_, rfl⟩
      · rintro ⟨h', h''⟩
        obtain rfl : i = 2 := congrArg Prod.fst h'
        simp [HalfSpaceLattice.step] at h''
      · fin_cases i <;> simp [endEdge, HalfSpaceLattice.step]
    · exact ⟨⟨⟨(a, b, c), exampleLattice.nodeOf _ (i, true)⟩, Sum.inl (i, true)⟩,
        hmem _ _ h₀ ⟨fun h' => by simp at h', rfl⟩, rfl, rfl⟩
    · refine ⟨⟨⟨p, ⟨k.1 + 1, by have := k.isLt; omega⟩⟩, Sum.inr false⟩,
        hmem _ _ h₀ (Nat.succ_pos _), ?_, rfl⟩
      have := k.isLt
      simp only [endEdge, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.ext_iff]
      simp; omega
    · refine ⟨⟨⟨p, ⟨k.1, by have := k.isLt; omega⟩⟩, Sum.inr true⟩,
        hmem _ _ h₀ (by have := k.isLt; change k.1 + 1 < nodeCount p; omega), ?_, rfl⟩
      have := k.isLt
      simp only [endEdge, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.ext_iff]
      simp; omega
  set I := S.image fun a => endEdge a.1 a.2 with hI
  have key : ∀ s : Bool,
      ∏ a ∈ S.filter (fun a => End.sense a.2 = s), δ (endEdge a.1 a.2) = ∏ e ∈ I, δ e := by
    intro s
    rw [← Finset.prod_image (f := δ) (g := fun a : Σ _ : Node, End => endEdge a.1 a.2)]
    · refine Finset.prod_subset (Finset.image_subset_image (Finset.filter_subset _ _))
        fun e _ he => ?_
      by_contra hne
      obtain ⟨a, ha, hae, has⟩ := hex s e hne
      exact he (Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, has⟩, hae⟩)
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, hS, Finset.mem_sigma] at ha hb
      obtain ⟨h₁, h₂⟩ := endEdge_inj ha.1.2 hb.1.2 hab (ha.2.trans hb.2.symm)
      exact Sigma.ext h₁ (heq_of_eq h₂)
  rw [← Finset.prod_filter_mul_prod_filter_not S fun a => End.sense a.2 = true, key true,
    show (S.filter fun a => ¬End.sense a.2 = true) = S.filter fun a => End.sense a.2 = false by
      simp, key false, Int.units_mul_self]

/-- The parity of the charges at finitely many nodes as an operator. -/
noncomputable def chargeOp (C : Finset Node) (Λ : Finset Site) :
    VolumeOp (localDim (signTheory false)) Λ :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun c => ((charge C (labelling c) : ℤ) : ℂ))

/-- The entries of a parity. -/
theorem opMatrix_chargeOp (C : Finset Node) (u v : ∀ y : Λ, Fin (localDim (signTheory false) y)) :
    opMatrix (chargeOp C Λ) u v = if u = v then ((charge C (labelling v) : ℤ) : ℂ) else 0 := by
  rw [opMatrix, chargeOp, StarAlgEquiv.symm_apply_apply, Matrix.diagonal_apply]
  split_ifs with h <;> simp [h]

/-- A larger volume has the same parity. -/
theorem includeOp_chargeOp {C : Finset Node} (h : X ⊆ Λ)
    (hC : ∀ x ∈ C, nodeSites exampleLattice x ⊆ X) :
    includeOp h (chargeOp C X) = chargeOp C Λ := by
  classical
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [opMatrix_includeOp, opMatrix_chargeOp, opMatrix_chargeOp, ← ite_and]
  refine if_congr ⟨fun ⟨h₁, h₂⟩ => funext fun y => ?_, fun h' => ?_⟩ ?_ rfl
  · by_cases hy : (y : Site) ∈ X
    · exact congrFun h₂ ⟨y, hy⟩
    · exact h₁ y hy
  · exact ⟨fun _ _ => by rw [h'], by rw [h']⟩
  · refine congrArg (fun z : ℤˣ => ((z : ℤ) : ℂ))
      (Finset.prod_congr rfl fun x hx => Finset.prod_congr rfl fun e he => ?_)
    have hs : Sum.inl (endEdge x e) ∈ X :=
      hC x hx (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he))
    simp only [labelling, flowLabel, dif_pos hs, dif_pos (h hs), stateOn]

/-- A flip multiplies a parity by the parity of its signs. -/
theorem flipOp_chargeOp_flipOp {C : Finset Node}
    (hC : ∀ x ∈ C, nodeSites exampleLattice x ⊆ Λ) (f : Edge → ℤˣ) :
    flipOp f Λ * chargeOp C Λ * flipOp f Λ = ((charge C f : ℤ) : ℂ) • chargeOp C Λ := by
  classical
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [(opMatrix_mul_flipOp f _ u v).1, (opMatrix_mul_flipOp f _ u _).2, opMatrix_chargeOp,
    show opMatrix (((charge C f : ℤ) : ℂ) • chargeOp C Λ) =
      ((charge C f : ℤ) : ℂ) • opMatrix (chargeOp C Λ) from map_smul _ _ _, Matrix.smul_apply,
    opMatrix_chargeOp, smul_eq_mul, mul_ite, mul_zero]
  refine if_congr ⟨fun h => by simpa [flipped_flipped] using congrArg (flipped f) h, congrArg _⟩
    ?_ rfl
  rw [← Int.cast_mul, ← Units.val_mul, ← charge_mul]
  refine congrArg (fun z : ℤˣ => ((z : ℤ) : ℂ))
    (Finset.prod_congr rfl fun x hx => Finset.prod_congr rfl fun e he => ?_)
  rw [labelling_flipped f v (hC x hx (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he))),
    Pi.mul_apply, mul_comm]

/-- A parity commutes with what acts on edges within its vertices. -/
theorem commute_chargeOp_includeOp {Q : Finset Point} (h : X ⊆ Λ)
    (hX : ∀ y ∈ X, sitePoint y ∈ Q ∧ ∀ d, HalfSpaceLattice.step (sitePoint y) d ∈ Q)
    (t : VolumeOp (localDim (signTheory false)) X) :
    Commute (chargeOp (Q.sigma fun _ => Finset.univ) Λ) (includeOp h t) := by
  classical
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  have hmul : ∀ a b : VolumeOp (localDim (signTheory false)) Λ,
      opMatrix (a * b) = opMatrix a * opMatrix b := map_mul _
  rw [hmul, hmul, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single u,
    Finset.sum_eq_single v, opMatrix_chargeOp, opMatrix_chargeOp, if_pos rfl, if_pos rfl,
    opMatrix_includeOp]
  rotate_left
  · exact fun w _ hw => by rw [opMatrix_chargeOp, if_neg hw, mul_zero]
  · exact fun hw => absurd (Finset.mem_univ _) hw
  · exact fun w _ hw => by rw [opMatrix_chargeOp, if_neg (Ne.symm hw), zero_mul]
  · exact fun hw => absurd (Finset.mem_univ _) hw
  split_ifs with hoff
  · have hone : charge (Q.sigma fun _ => Finset.univ) (labelling u * labelling v) = 1 :=
      charge_eq_one_of_inner fun e he => by
        by_cases hs : Sum.inl e ∈ X
        · exact hX _ hs
        · refine absurd ?_ he
          have heq : labelling u e = labelling v e := by
            by_cases hΛ : Sum.inl e ∈ Λ
            · exact flowLabel_congr_site hΛ (hoff ⟨_, hΛ⟩ hs)
            · simp only [labelling, flowLabel, dif_neg hΛ]
          rw [Pi.mul_apply, heq, Int.units_mul_self]
    rw [charge_mul] at hone
    rw [show charge _ (labelling u) = charge _ (labelling v) from
      (mul_inv_eq_one.1 ((congrArg _ (Int.units_inv_eq_self _)).trans hone)), mul_comm]
  · ring

/-- A state with value one at the vertex terms does not see a parity. -/
theorem apply_chargeOp_mul (hι : IsQuasiLocalAlgebra (localDim (signTheory false)) ι)
    {ω : A →ₗ[ℂ] ℂ} (hω : CStarAlgebra.IsState ω)
    (hA : ∀ x, ω (ι _ (vertexTerm exampleLattice (signTheory false) x)) = 1) (C : Finset Node)
    (hC : ∀ x ∈ C, nodeSites exampleLattice x ⊆ Λ) (b : A) :
    ω (ι Λ (chargeOp C Λ) * b) = ω b := by
  classical
  induction C using Finset.induction_on generalizing b with
  | empty =>
    have : chargeOp ∅ Λ = 1 := by
      simp [chargeOp, charge]
    rw [this, map_one, one_mul]
  | insert x C hx ih =>
    have hsub := hC x (Finset.mem_insert_self x C)
    have hmul : ∀ a b : VolumeOp (localDim (signTheory false)) Λ,
        opMatrix (a * b) = opMatrix a * opMatrix b := map_mul _
    have hsplit : chargeOp (insert x C) Λ = chargeOp {x} Λ * chargeOp C Λ := by
      refine opMatrix_injective (Matrix.ext fun u v => ?_)
      simp only [hmul, Matrix.mul_apply, opMatrix_chargeOp, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, ite_mul, zero_mul]
      refine if_congr Iff.rfl ?_ rfl
      rw [← Int.cast_mul, ← Units.val_mul]
      simp only [charge, Finset.prod_insert hx, Finset.prod_singleton]
    have habs : includeOp hsub (vertexTerm exampleLattice (signTheory false) x) * chargeOp {x} Λ =
        includeOp hsub (vertexTerm exampleLattice (signTheory false) x) := by
      refine opMatrix_injective (Matrix.ext fun u v => ?_)
      simp only [hmul, Matrix.mul_apply, opMatrix_chargeOp, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      by_cases h : IsAdmissibleAt exampleLattice (signTheory false) v x ∧ u = v
      · have hc : charge {x} (labelling v) = 1 := by
          rw [charge, Finset.prod_singleton]
          exact isClosedAt_labelling hsub h.1
        rw [hc, Units.val_one, Int.cast_one, mul_one]
      · rw [(opMatrix_includeOp_vertexTerm_toric hsub u v).2 h, zero_mul]
    have hproj : IsStarProjection (ι Λ (includeOp hsub
        (vertexTerm exampleLattice (signTheory false) x))) := by
      rw [hι.apply_includeOp]
      exact (isStarProjection_vertexTerm _ _ x).map (ι _)
    have h1 : ω (ι Λ (includeOp hsub (vertexTerm exampleLattice (signTheory false) x))) = 1 := by
      rw [hι.apply_includeOp]
      exact hA x
    rw [hsplit, map_mul (ι Λ), mul_assoc, ← (hω.apply_compress hproj h1 _).1, ← mul_assoc,
      ← map_mul (ι Λ), habs, (hω.apply_compress hproj h1 _).1,
      ih (fun y hy => hC y (Finset.mem_insert_of_mem hy))]

end HigherFusion.WalkerWang
