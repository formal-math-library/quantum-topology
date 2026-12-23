/-
Sutured instanton homology of a surface with several components.
-/
import Canon.Lemmas.BarNatan.Underlying.Parts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Proofs.SimultaneousEigenspace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Proofs.SurfaceComponents
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.SingleCrossing
import Canon.Lemmas.Surface.TypeEuler

/-!
# Sutured instanton homology of a surface with several components

The operator of a surface is the sum of those of its components, and so the top eigenvalue is taken
where all components have theirs.

## Main results

* `InstantonFloer.Admissible.OrientationData.suturedHomology_eq_iInf_eigenspace`: the simultaneous
  eigenspace of the operators of all components.
-/

open scoped Manifold ContDiff
open Set Module Filter Topology FurtherProofs.InstantonKnot FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {p : ℂ} {P : End ℂ V}

/-- On the generalised eigenspace of `P` no eigenvalue of `T` is above `a`. -/
private def IsTop (P : End ℂ V) (p : ℂ) (T : End ℂ V) (a : ℂ) : Prop :=
  ∀ z, T.maxGenEigenspace z ⊓ P.maxGenEigenspace p ≠ ⊥ → z = a ∨ z.re < a.re

private theorem IsTop.add [FiniteDimensional ℂ V] {S T : End ℂ V} {a b : ℂ} (hS : IsTop P p S a)
    (hT : IsTop P p T b) (hST : Commute S T) (hSP : Commute S P) :
    IsTop P p (S + T) (a + b) ∧ (S + T).maxGenEigenspace (a + b) ⊓ P.maxGenEigenspace p ≤
      S.maxGenEigenspace a ⊓ T.maxGenEigenspace b := by
  have hc : Commute (S + T) S := (Commute.refl S).add_left hST.symm
  have hd (z) := Submodule.eq_iSup_inf_genEigenspace (f := S) ⊤
    (p := (S + T).maxGenEigenspace z ⊓ P.maxGenEigenspace p)
    (fun x hx => ⟨End.mapsTo_maxGenEigenspace_of_comm hc z hx.1,
      End.mapsTo_maxGenEigenspace_of_comm hSP.symm p hx.2⟩) (End.iSup_maxGenEigenspace_eq_top S)
  have key {x : V} {z w : ℂ} (hx : x ∈ (S + T).maxGenEigenspace z ⊓ P.maxGenEigenspace p)
      (hw : x ∈ S.maxGenEigenspace w) (h0 : x ≠ 0) :
      x ∈ T.maxGenEigenspace (z - w) ∧ (w = a ∨ w.re < a.re) ∧ (z - w = b ∨ (z - w).re < b.re) := by
    have h1 : x ∈ T.maxGenEigenspace (z - w) := by
      have := mem_maxGenEigenspace_add (hc.smul_right (-1 : ℂ)) hx.1
        (mem_maxGenEigenspace_smul (-1) hw)
      simpa [sub_eq_add_neg] using this
    exact ⟨h1, hS w fun h => h0 ((Submodule.eq_bot_iff _).1 h x ⟨hw, hx.2⟩),
      hT _ fun h => h0 ((Submodule.eq_bot_iff _).1 h x ⟨h1, hx.2⟩)⟩
  refine ⟨fun z hz => ?_, fun x hx => ?_⟩
  · rw [hd, ne_eq, iSup_eq_bot, not_forall] at hz
    obtain ⟨w, hw⟩ := hz
    obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
    obtain ⟨-, rfl | h1, h2⟩ := key hx.1 hx.2 h0
    · exact h2.imp (fun h => by rw [← h, add_sub_cancel]) fun h => by
        simp only [Complex.sub_re, Complex.add_re] at h ⊢
        linarith
    · refine .inr ?_
      obtain h2 | h2 := h2
      · rw [← h2, Complex.add_re, Complex.sub_re]
        linarith
      · simp only [Complex.sub_re, Complex.add_re] at h2 ⊢
        linarith
  · have h1 := (hd (a + b)).le hx
    refine (iSup_le fun w y hy => ?_ : _ ≤ S.maxGenEigenspace a ⊓ T.maxGenEigenspace b) h1
    by_cases h0 : y = 0
    · exact h0 ▸ zero_mem _
    obtain ⟨h1, rfl | h2, h3⟩ := key hy.1 hy.2 h0
    · exact ⟨hy.2, by rwa [add_sub_cancel_left] at h1⟩
    · exfalso
      obtain h3 | h3 := h3
      · have := congrArg Complex.re h3
        simp only [Complex.sub_re, Complex.add_re] at this
        linarith
      · simp only [Complex.sub_re, Complex.add_re] at h3
        linarith

private theorem IsTop.sum [FiniteDimensional ℂ V] {ι : Type*} (F : Finset ι) {T : ι → End ℂ V}
    {a : ι → ℂ} (h : ∀ i, IsTop P p (T i) (a i)) (hT : ∀ i j, Commute (T i) (T j))
    (hP : ∀ i, Commute (T i) P) : IsTop P p (∑ i ∈ F, T i) (∑ i ∈ F, a i) ∧
      ∀ i ∈ F, (∑ i ∈ F, T i).maxGenEigenspace (∑ i ∈ F, a i) ⊓ P.maxGenEigenspace p ≤
        (T i).maxGenEigenspace (a i) := by
  classical
  induction F using Finset.induction with
  | empty =>
    refine ⟨fun z hz => .inl (by_contra fun h => ?_), by simp⟩
    obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 hx.1
    rw [Finset.sum_empty, zero_sub, ← neg_smul, smul_pow, one_pow, LinearMap.smul_apply,
      End.one_apply] at hk
    exact (smul_ne_zero (pow_ne_zero k (neg_ne_zero.2 h)) h0) hk
  | insert i F hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h1 := (h i).add ih.1 (.sum_right _ _ _ fun j _ => hT i j) (hP i)
    refine ⟨h1.1, fun j hj => ?_⟩
    obtain rfl | hj := Finset.mem_insert.1 hj
    · exact h1.2.trans inf_le_left
    · exact fun x hx => ih.2 j hj ⟨(h1.2 hx).2, hx.2⟩

end Algebra

/-- The value of a homomorphism on a product of maps to the circle. -/
theorem IsAdditive.prod {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {A : Type*} [AddCommGroup A] {K : (N → ℂ) → A} (hK : IsAdditive K) {ι : Type*} (F : Finset ι)
    {θ : ι → N → ℂ} (h : ∀ i, IsCircleMap (θ i)) :
    IsCircleMap (fun y => ∏ i ∈ F, θ i y) ∧ K (fun y => ∏ i ∈ F, θ i y) = ∑ i ∈ F, K (θ i) := by
  classical
  induction F using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact ⟨⟨contMDiff_const, fun _ => norm_one⟩, hK.const norm_one⟩
  | insert i F hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨(h i).mul ih.1, (hK.mul (h i) ih.1).trans (congrArg _ ih.2)⟩

end FurtherProofs.InstantonKnot

namespace InstantonFloer.Admissible

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {w : Set Y} {R R' : FibreSurface (𝓡 3) Y}

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] in
/-- The parity of a bundle on a surface depends only on the class of its map to the circle. -/
theorem FibreSurface.IsOdd.of_sameClassOn (h : R.IsOdd w) (hs : SameClassOn univ R.map R'.map) :
    R'.IsOdd w := by
  obtain ⟨z, ht, ho⟩ := h
  have hR : IsCircleMap R.map := ⟨R.2.2.1, R.2.2.2.1⟩
  have hR' : IsCircleMap R'.map := ⟨R'.2.2.1, R'.2.2.2.1⟩
  obtain ⟨n, c, hc⟩ := Supplements.exists_isCircles ht
  choose m hm using fun k => exists_hasDegree_circle hR (c k)
  obtain ⟨z', ht'⟩ := Supplements.exists_isTransverseCurve_turn ht hR'
  exact ⟨z', ht', (hc.odd_ncard_iff (Supplements.isCircleMap_turn hR' z') ht' fun k =>
    Supplements.hasDegree_turn ((hm k).of_sameClassOn ⟨continuous_circle (c k),
      periodic_circle (c k), fun _ => trivial⟩ hs) z').2
    ((hc.odd_ncard_iff (Supplements.isCircleMap_turn hR z) ht fun k =>
      Supplements.hasDegree_turn (hm k) z).1 ho)⟩

variable [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {ι : Type*} [Fintype ι]
  {C : ι → FibreSurface (𝓡 3) Y}

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [ConnectedSpace Y] in
/-- If the bundle is odd on all components of a connected surface, then it is odd on the surface. -/
private theorem FibreSurface.isOdd_of_isConnected [Nonempty ι] (hC : ∀ i, IsConnected (C i).carrier)
    (hd : Pairwise fun i j => Disjoint (C i).carrier (C j).carrier)
    (hR : ⋃ i, (C i).carrier = R.carrier)
    (hs : SameClassOn univ R.map fun y => ∏ i, (C i).map y) (hw : ∀ i, (C i).IsOdd w)
    (hc : IsConnected R.carrier) : R.IsOdd w := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hcl (j) : IsClosed (C j).carrier := by
    rw [show (C j).carrier = {y | (C j).map y = 1} from (C j).2.1]
    exact isClosed_eq (C j).2.2.1.continuous continuous_const
  have hi (j) : j = i := by
    by_contra h
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hc.isPreconnected (C i).carrier
      (⋃ j ∈ Finset.univ.erase i, (C j).carrier) (hcl i) (isClosed_biUnion_finset fun j _ => hcl j)
      (fun y hy => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hR.ge hy)
        by_cases hij : j = i
        · exact .inl (hij ▸ hj)
        · exact .inr (mem_biUnion (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩) hj))
      ((hC i).nonempty.imp fun y hy => ⟨hR.le (mem_iUnion_of_mem i hy), hy⟩)
      ((hC j).nonempty.imp fun y hy => ⟨hR.le (mem_iUnion_of_mem j hy),
        mem_biUnion (Finset.mem_erase.2 ⟨h, Finset.mem_univ j⟩) hy⟩)
    obtain ⟨k, hk, hy'⟩ := mem_iUnion₂.1 hy'
    exact disjoint_left.1 (hd (Finset.ne_of_mem_erase hk)) hy' hy
  exact (hw i).of_sameClassOn (hs.symm.congr (fun y _ => Finset.prod_eq_single i
    (fun j _ h => (h (hi j)).elim) fun h => (h (Finset.mem_univ i)).elim) fun _ _ => rfl)

omit [ConnectedSpace Y] in
/-- The genus of a surface with several components. -/
private theorem FibreSurface.two_mul_genus_sub_two (o : Manifold.Orientation (𝓡 3) Y)
    (hC : ∀ i, IsConnected (C i).carrier)
    (hd : Pairwise fun i j => Disjoint (C i).carrier (C j).carrier)
    (hR : ⋃ i, (C i).carrier = R.carrier) : 2 * R.genus - 2 = ∑ i, (2 * (C i).genus - 2) := by
  have hcl (j) : IsClosed (C j).carrier := by
    rw [show (C j).carrier = {y | (C j).map y = 1} from (C j).2.1]
    exact isClosed_eq (C j).2.2.1.continuous continuous_const
  have hT (i) : ∃ g, Surface.IsOfType (C i).carrier g 0 0 := by
    have h := hC i
    rw [show (C i).carrier = {y | (C i).map y = 1} from (C i).2.1] at h ⊢
    exact exists_isOfType_fibre o ⟨(C i).2.2.1, (C i).2.2.2.1⟩
      (fun y hy => mfderiv_ne_zero hy ((C i).2.2.2.2 y hy)) h
  choose g hg using hT
  have hχ (i) := (hg i).eulerCharacteristic_eq_of_compact
  have h1 := (BarNatan.Underlying.eulerCharacteristic_biUnion (s := Finset.univ)
    (fun i _ => (hcl i).isCompact) (fun i _ j _ h => hd h) fun i _ => (hχ i).1).2
  have h2 : ⋃ i ∈ (Finset.univ : Finset ι), (C i).carrier = R.carrier := by simpa using hR
  rw [h2, Finset.sum_congr rfl fun i _ => (hχ i).2] at h1
  have h3 (i) : 2 * (C i).genus - 2 = -(2 - 2 * g i - (0 : ℕ)) := by
    rw [FibreSurface.genus, (hχ i).2]
    omega
  rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_neg_distrib, ← h1, FibreSurface.genus]
  have h4 : Even (AlgebraicTopology.eulerCharacteristic R.carrier) := by
    rw [h1]
    exact Finset.even_sum _ fun i _ => ⟨1 - g i, by push_cast; ring⟩
  obtain ⟨k, hk⟩ := h4
  omega

/-- **Sutured instanton homology is the simultaneous eigenspace for all components.**  Let `R` be a
closed oriented surface in a closed connected oriented 3-manifold, with components `C i` on each of
which the bundle is odd.  Then `I_*(Y|R)_w` consists of the common eigenvectors of `μ(C i)` for
`2 g_i - 2` and of `μ(point)` for `2`. -/
theorem OrientationData.suturedHomology_eq_iInf_eigenspace [Nonempty ι] {a : FloerData o w}
    (d : OrientationData a) (hC : ∀ i, IsConnected (C i).carrier)
    (hd : Pairwise fun i j => Disjoint (C i).carrier (C j).carrier)
    (hR : ⋃ i, (C i).carrier = R.carrier)
    (hs : ∀ i, ∀ y ∈ (C i).carrier, ∀ᶠ x in 𝓝 y, 0 < ((C i).map x).im ↔ 0 < (R.map x).im)
    (hw : ∀ i, (C i).IsOdd w) :
    d.suturedHomology R = (⨅ i, End.eigenspace (d.mu (C i)) (2 * ((C i).genus : ℂ) - 2)) ⊓
      End.eigenspace d.muPoint 2 := by
  have hp := FibreSurface.sameClassOn_prod hd hR hs
  have L := valueLaws
  have hc (i) : IsCircleMap (C i).map := ⟨(C i).2.2.1, (C i).2.2.2.1⟩
  choose _ ht ho using id hw
  choose z g hS hg using fun i => Supplements.exists_isOddSurface o (hC i) (ht i) (ho i)
  have i₀ : ι := Classical.arbitrary ι
  let A := (hS i₀).marked o
  have hK := L.isAdditive_mu (A := A) d
  have hmu : d.mu R = ∑ i, d.mu (C i) :=
    (hK.eq_of_sameClassOn ⟨R.2.2.1, R.2.2.2.1⟩ (hK.prod _ hc).1 hp).symm.trans (hK.prod _ hc).2
  have hgen : 2 * (R.genus : ℂ) - 2 = ∑ i, (2 * ((C i).genus : ℂ) - 2) := by
    exact_mod_cast congrArg (Int.cast (R := ℂ)) (FibreSurface.two_mul_genus_sub_two o hC hd hR)
  have htop (i) : IsTop d.muPoint 2 (d.mu (C i)) (2 * ((C i).genus : ℂ) - 2) := fun x hx => by
    have h1 : d.muOfMap (fun y => z i * (C i).map y) = d.mu (C i) :=
      hK.eq_of_sameClassOn (hc i) (hS i).toIsCircleMap (.const_mul (Circle.norm_coe _) _ _)
    obtain ⟨k, hk, rfl⟩ := allLaws.exists_eq_two_mul (A := A) (hS i) d (h1 ▸ hx)
    rw [hg] at hk
    obtain h2 | h2 : k = (C i).genus - 1 ∨ k < (C i).genus - 1 := by
      have := (le_abs_self k).trans_lt hk
      omega
    · exact .inl (by rw [h2]; push_cast; ring)
    · refine .inr ?_
      have : (k : ℝ) < (C i).genus - 1 := by exact_mod_cast h2
      simp only [Complex.mul_re, Complex.sub_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.intCast_re, zero_mul, sub_zero]
      linarith
  have : FiniteDimensional ℂ d.homology := Marked.finiteDimensional_homology (A := A) d
  have hsum := IsTop.sum Finset.univ htop (fun i j => L.commute_mu (A := A) d (hc i) (hc j))
    fun i => L.commute_muPoint (A := A) d (hc i)
  rw [OrientationData.suturedHomology, if_neg fun h => h.2
    (FibreSurface.isOdd_of_isConnected hC hd hR hp hw h.1), topEigenspace, hmu, hgen]
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · have h1 (i) : x ∈ End.eigenspace (d.mu (C i)) (2 * ((C i).genus : ℂ) - 2) ⊓
        End.eigenspace d.muPoint 2 := by
      rw [← d.suturedHomology_eq_inf_eigenspace (hC i) (hw i), OrientationData.suturedHomology,
        if_neg fun h => h.2 (hw i)]
      exact ⟨hsum.2 i (Finset.mem_univ i) hx, hx.2⟩
    exact ⟨Submodule.mem_iInf _ |>.2 fun i => (h1 i).1, (h1 i₀).2⟩
  · refine ⟨End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 ?_),
      End.eigenspace_le_maxGenEigenspace hx.2⟩
    rw [LinearMap.sum_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ =>
      End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hx.1 i)

end InstantonFloer.Admissible
