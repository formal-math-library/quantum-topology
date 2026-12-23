/-
Exactness modulo two of a closed three-orbifold which is cut and glued again crosswise.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.LocalGroups
import Canon.Lemmas.FurtherProofs.Orbifold.Join.DualJoin
import Canon.Lemmas.FurtherProofs.Orbifold.Join.DualTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.MiddleCut
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Neck
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.SliceTube
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Crossing
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.DifferentialSquare
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Symmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerSymmetries
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Parts

/-!
# Exactness modulo two of a crossing

Two closed three-orbifolds `A` and `B` are cut along copies of a closed two-orbifold and glued again
crosswise, which gives `C`.  There is one generator for `B`.  An automorphism of the bundle which is
dual to the surface permutes the generators for `A` without fixed points.  If all cycles modulo two
for `C` are boundaries then this is so for `A`: the automorphism extends over the bordisms of the
excision, and over the product of the surface and the circle it exchanges the two generators.

## Main result

* `FurtherProofs.Orbifold.ModTwoSlice.IsExact.of_isCrossing`
-/

open scoped Manifold ContDiff Quaternion
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join (far)
open Join SliceType

/-- The square of the differential is diagonal. -/
private theorem ModTwoSlice.exists_boundary_boundary (N : ModTwoSlice)
    (h : N.datum.cylinder.IsRegularUpTo N.datum.perturbation 2) (s : N.Generator) :
    ∃ c : ZMod 2, N.boundary (N.boundary (Finsupp.single s 1)) = Finsupp.single s c := by
  have h1 (f : N.Generator →₀ ZMod 2) (t : N.Generator) :
      N.boundary f t = ∑ s, f s * N.differential s t := by
    simp [boundary, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  refine ⟨(N.differential * N.differential) s s, Finsupp.ext fun t => ?_⟩
  have h2 : N.boundary (N.boundary (Finsupp.single s 1)) t =
      (N.differential * N.differential) s t := by
    rw [h1, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [h1]
    simp [Finsupp.single_apply]
  rw [h2, Finsupp.single_apply]
  split_ifs with h3
  · rw [h3]
  · exact N.differential_mul_self_apply h h3

/-- The circles near the unit circle. -/
private theorem exp_mem_Ioo {s : ℝ} (hs : |s| < 1 / 10) :
    Real.exp (2 * Real.pi * s) ∈ Ioo (1 / 2 : ℝ) 2 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.pi_lt_d2
  have h3 := Real.pi_pos
  obtain ⟨h4, h5⟩ := abs_lt.1 hs
  constructor
  · rw [← Real.log_lt_iff_lt_exp one_half_pos, one_div, Real.log_inv]
    nlinarith
  · rw [← Real.lt_log_iff_exp_lt two_pos]
    nlinarith

/-- **Exactness modulo two** passes from a crossing to the slice with which it began. -/
theorem ModTwoSlice.IsExact.of_isCrossing {S Y Y' : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [OrbifoldSpace (𝓡 2) S] [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [OrbifoldSpace (𝓡 3) Y] [TopologicalSpace Y'] [OrbifoldSpace (𝓡 3) Y']
    {TS : MetricFrame (𝓡 2) S 2} {G : QuaternionBundle TS} {T : MetricFrame (𝓡 3) Y 3}
    {F : QuaternionBundle T} {T' : MetricFrame (𝓡 3) Y' 3} {F' : QuaternionBundle T'}
    {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
    {Ψ : Y ≃ Y'} (hΨ : IsCrossing G F F' u v Ψ) {ξ : S → ℍ[ℝ]} (hξ : G.IsSmooth ξ)
    (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) {A B C K : ModTwoSlice}
    {y : A.datum.Slice → Y} {m : A.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {z : B.datum.Slice → Y}
    {n : B.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {y' : C.datum.Slice → Y'}
    {m' : C.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {k : K.datum.Slice → S × Circle}
    {l : K.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hy : IsDivision (Sum.elim (fun _ : Unit => A) fun _ : Unit => B) F
      (Sum.rec (fun _ => y) fun _ => z) (Sum.rec (fun _ => m) fun _ => n))
    (hy' : IsDivision (fun _ : Unit => C) F' (fun _ => y') fun _ => m')
    (hk : IsRing (fun _ : Unit => K) G (fun _ => k) fun _ => l)
    (hA : ∀ p, u false p ∈ range y) (hB : ∀ p, u true p ∈ range z)
    -- the automorphisms which are dual to the surface
    (a : A.datum.Symmetries Unit) (ha : ∀ x q, m x (a.turn () x q) =
      collarRotor (u false) (-ξ) (y x) * m x q * (collarRotor (u false) (-ξ) (y x))⁻¹)
    (haD : a.Detects) (ha' : ∀ s, a.perm () s ≠ s) (b : B.datum.Symmetries Unit)
    (hb : ∀ x q, n x (b.turn () x q) =
      collarRotor (u true) ξ (z x) * n x q * (collarRotor (u true) ξ (z x))⁻¹)
    (κ : K.datum.Symmetries Unit) (hκ : ∀ x q, l x (κ.turn () x q) =
      ringRotor ξ (k x) * l x q * (ringRotor ξ (k x))⁻¹) (hκD : κ.Detects)
    -- the generators
    (hA₂ : A.datum.cylinder.IsRegularUpTo A.datum.perturbation 2)
    (hB₂ : Nonempty (Unique B.Generator)) (hK : Nonempty K.Generator)
    (hK₂ : ∀ s t : K.Generator, t ≠ s ↔ t = κ.perm () s)
    (hC : C.IsExact) : A.IsExact := by
  have hu := hΨ.isPair
  have hfar : 1 < far := Real.one_lt_exp_iff.2 (by positivity)
  have hY : HasIndexStep 2 (𝓡 3) Y :=
    ⟨by norm_num, hy.hasOrder fun _ => (SliceDatum.hasIndexStep _).hasOrder⟩
  obtain ⟨Z, _, _, _, T₀, F₀, i, r, t, hJ, hi, hr⟩ := hu.exists_isJoin (G := G) hΨ.agreesAlong
  obtain ⟨Φ, b₀, hΦ, hΦ1, hΦ2, hΦ3⟩ := hJ.exists_isBundleMap_dual hu hr hξ h1
  have hN (N : ModTwoSlice) : ConnectedSpace (datum N).Slice := N.connectedSpace
  have h₁ (p) : ∃ (_ : Unit) (x : A.datum.Slice), y x = u false p := ⟨(), hA p⟩
  have h₂ (p) : ∃ (_ : Unit) (x : B.datum.Slice), z x = u true p := ⟨(), hB p⟩
  -- the join is cut in two ways
  obtain ⟨V₂, L, R, c₂, c₂', e₂, f₂, g₂, S₂, hV₂, h3, h4, h5⟩ :=
    hJ.exists_ringCut hu hΨ.agreesAlong hi hr hY hy hk h₁ h₂ le_rfl
  have : Nonempty Y' := ⟨Ψ (u true (0, Classical.arbitrary S))⟩
  obtain ⟨c, hcs, hct, hca, hcp, -⟩ := hJ.exists_neck hΨ hi hr
  obtain ⟨V₁, W, W', c₁, c₁', e₁, f₁, g₁, S₁, hV₁, h6, h7, h8⟩ :=
    hJ.exists_middleCut hu hΨ.agreesAlong hi hr hY hy hy' hcs hct hca hcp hfar.le
  obtain ⟨i₁, hV⟩ :=
    (h6.reindex (Equiv.sumEmpty _ _).symm (Equiv.emptySum _ _).symm).isIsomorphism h3
  -- the tubes are closed
  have : Nonempty Y := ⟨u true (0, Classical.arbitrary S)⟩
  obtain ⟨g, hg, hgF⟩ := hJ.exists_isUnfolding hu hΨ.agreesAlong hi
  obtain ⟨X, hX⟩ := SliceType.exists_isCylinder A A.datum.hasIndexStep
  obtain ⟨X', hX'⟩ := SliceType.exists_isCylinder B B.datum.hasIndexStep
  obtain ⟨Z₁, L₁, C₁, l₃, r₃, c₃, c₃', j₃, i₃, a₃, S₃, hZ₁, hZX, hL₁⟩ := exists_lateSliceTube
    (i₀ := Sum.inl ()) hY hX hy (hu.source_eq false) (hΨ.agreesAlong false) hA hk
  obtain ⟨Z₂, C₂, R₁, l₄, r₄, c₄, c₄', j₄, i₄, a₄, S₄, hZ₂, hZX', hR₁⟩ := exists_earlySliceTube
    (i₀ := Sum.inr ()) hY hX' hy (hu.source_eq true) (hΨ.agreesAlong true) hB hk
  obtain ⟨i₂, hL⟩ := (hL₁.congr (by simp) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl).isIsomorphism (hg.isPart_left hgF hJ le_rfl hy h₁ h₂ h4)
  obtain ⟨i₅, hR⟩ := (hR₁.congr (by simp) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl).isIsomorphism (hg.isPart_right hgF hJ le_rfl hy h₁ h₂ h5)
  -- the automorphism on the ends
  have ht := hJ.isTimed hu hi hr hfar.le
  have hyz (x x') : y x ≠ z x' := fun h =>
    Sum.inl_ne_inr (congrArg Sigma.fst (@hy.bijective.1 ⟨.inl (), x⟩ ⟨.inr (), x'⟩ h))
  have hyA (x) : collarRotor (u true) ξ (y x) = 1 := if_neg fun h => by
    obtain ⟨p, -, hp⟩ := (u true).image_source_eq_target.ge h
    obtain ⟨x', hx'⟩ := hB p
    exact hyz x x' (hp.symm.trans hx'.symm)
  have hzB (x) : collarRotor (u false) (-ξ) (z x) = 1 := if_neg fun h => by
    obtain ⟨p, -, hp⟩ := (u false).image_source_eq_target.ge h
    obtain ⟨x', hx'⟩ := hA p
    exact hyz x' x (hx'.trans hp)
  have hΦA {s : ℝ} (hs : s ≤ -far) (x q) : Φ (i (s, y x)) (m x q) = m x (a.turn () x q) := by
    rw [hΦ2 s hs, ha, hyA, mul_one]
  have hΦB {s : ℝ} (hs : s ≤ -far) (x q) : Φ (i (s, z x)) (n x q) = n x (b.turn () x q) := by
    rw [hΦ2 s hs, hb, hzB, one_mul]
  have hΦ0 {s : ℝ} (hs : far < s) (x) : Φ (i (s, x)) = .refl ℝ ℍ[ℝ] := hΦ1 _ <| by
    rw [hJ.time_left _ (ht.mem_source (s, x) (lt_abs.2 (.inl hs)))]
    linarith
  have hΦK {s : ℝ} (hs : |s| < 1 / 10) (x q) :
      Φ (r (ring k (s, x))) (l x q) = l x (κ.turn () x q) :=
    (hΦ3 _ _ _ (exp_mem_Ioo hs) _).trans (hκ x q).symm
  -- the trivial symmetries
  obtain ⟨a', hta⟩ := A.datum.exists_symmetries_refl Unit
  obtain ⟨b', htb⟩ := B.datum.exists_symmetries_refl Unit
  obtain ⟨w, htw⟩ := C.datum.exists_symmetries_refl Unit
  have hΦA' {s : ℝ} (hs : far < s) (x q) : Φ (i (s, y x)) (m x q) = m x (a'.turn () x q) := by
    rw [hΦ0 hs, (hta ()).2]
    rfl
  have hΦB' {s : ℝ} (hs : far < s) (x q) : Φ (i (s, z x)) (n x q) = n x (b'.turn () x q) := by
    rw [hΦ0 hs, (htb ()).2]
    rfl
  -- the automorphism over the part which is cut along the ring
  let U₂ (x : V₂.Space) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (S₂ (e₂ x)).trans ((Φ (e₂ x)).trans (S₂ (e₂ x)).symm)
  have hU₂ (p : Z) : U₂ (e₂.symm p) = (S₂ p).trans ((Φ p).trans (S₂ p).symm) := by
    simp only [U₂, e₂.right_inv (h3.target_eq.ge (mem_univ p))]
  have hV₂a : V₂.IsSymmetry (fun _ => U₂) (Sum.rec (Sum.rec (fun _ => a) fun _ => b)
      (Sum.rec (fun _ => a') fun _ => b')) :=
    h3.isSymmetry (U := fun _ => Φ) (fun _ => ⟨b₀, hΦ⟩)
      (Sum.rec (fun _ => ⟨0, fun _ p q hp => hΦA (by linarith) p.2 q⟩)
        fun _ => ⟨0, fun _ p q hp => hΦB (by linarith) p.2 q⟩)
      (Sum.rec (fun _ => ⟨0, fun _ p q hp => hΦA' (by linarith) p.2 q⟩)
        fun _ => ⟨0, fun _ p q hp => hΦB' (by linarith) p.2 q⟩)
  have h9 {s : ℝ} (hs : 9 < s) : |(1 + s)⁻¹| < 1 / 10 := by
    rw [abs_of_pos (by positivity), one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  have hLa : L.IsSymmetry (fun _ x => U₂ ((f₂.trans e₂.symm) x))
      (Sum.rec (Sum.rec (fun _ => a) isEmptyElim) (Sum.rec (fun _ => a') fun _ => κ)) := by
    rw [show (fun (_ : Unit) x => U₂ ((f₂.trans e₂.symm) x)) = _ from
      funext₂ fun _ x => hU₂ (f₂ x)]
    exact h4.isSymmetry (U := fun _ => Φ) (fun _ => ⟨b₀, hΦ⟩)
      (Sum.rec (fun _ => ⟨0, fun _ p q hp => hΦA (by linarith) p.2 q⟩) isEmptyElim)
      (Sum.rec (fun _ => ⟨0, fun _ p q hp => hΦA' (by linarith) p.2 q⟩)
        fun _ => ⟨9, fun _ p q hp => hΦK ((abs_neg _).trans_lt (h9 hp)) p.2 q⟩)
  have hRa : R.IsSymmetry (fun _ x => U₂ ((g₂.trans e₂.symm) x))
      (Sum.rec (Sum.rec (fun _ => b) fun _ => κ) (Sum.rec (fun _ => b') isEmptyElim)) := by
    rw [show (fun (_ : Unit) x => U₂ ((g₂.trans e₂.symm) x)) = _ from
      funext₂ fun _ x => hU₂ (g₂ x)]
    exact h5.isSymmetry (U := fun _ => Φ) (fun _ => ⟨b₀, hΦ⟩)
      (Sum.rec (fun _ => ⟨0, fun _ p q hp => hΦB (by linarith) p.2 q⟩)
        fun _ => ⟨9, fun _ p q hp => hΦK (h9 (lt_neg.1 hp)) p.2 q⟩)
      (Sum.rec (fun _ => ⟨0, fun _ p q hp => hΦB' (by linarith) p.2 q⟩) isEmptyElim)
  -- the automorphism over the part which is cut at time zero
  let U₁ (x : V₁.Space) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    (i₁ x).trans ((U₂ ((e₁.trans e₂.symm) x)).trans (i₁ x).symm)
  have hU₁ {x : V₁.Space} (hx : -(1 / 2) ≤ t (e₁ x)) : U₁ x = .refl ℝ ℍ[ℝ] := by
    have h9 : U₂ ((e₁.trans e₂.symm) x) = .refl ℝ ℍ[ℝ] := by
      refine (hU₂ (e₁ x)).trans ?_
      rw [hΦ1 _ hx]
      exact LinearIsometryEquiv.self_trans_symm _
    show (i₁ x).trans ((U₂ _).trans _) = _
    rw [h9]
    exact LinearIsometryEquiv.self_trans_symm _
  have hVa := hV.isSymmetry hV₂a
  have hU₁' {p : Z} (hp : -(1 / 2) ≤ t p) : U₁ (e₁.symm p) = .refl ℝ ℍ[ℝ] :=
    hU₁ (by rwa [e₁.right_inv (h6.target_eq.ge (mem_univ p))])
  have hW' : W'.IsSymmetry (fun _ x => U₁ ((g₁.trans e₁.symm) x))
      (Sum.rec (Sum.rec isEmptyElim fun _ => w)
        (Sum.rec (Sum.rec (fun _ => a') fun _ => b') isEmptyElim)) := by
    have h9 (x : W'.Space) : U₁ ((g₁.trans e₁.symm) x) = .refl ℝ ℍ[ℝ] := hU₁' (p := g₁ x) <| by
      have h9 : 0 < t (g₁ x) := h8.target_eq.le (g₁.map_source (h8.source_eq.ge (mem_univ x)))
      linarith
    exact Bordism.isSymmetry_comp hV₁.source_right hV₁.agreesAlong_right (U := fun _ => U₁)
      hVa.exists_isBundleMap
      (Sum.rec isEmptyElim fun _ => ⟨0, fun _ p _ => (h9 _).trans ((htw ()).2 p.2).symm⟩)
      (Sum.rec (Sum.rec (fun _ => ⟨0, fun _ p _ => (h9 _).trans ((hta ()).2 p.2).symm⟩)
        fun _ => ⟨0, fun _ p _ => (h9 _).trans ((htb ()).2 p.2).symm⟩) isEmptyElim)
  have hW : W.IsSymmetry (fun _ x => U₁ ((f₁.trans e₁.symm) x))
      (Sum.rec (Sum.rec (Sum.rec (fun _ => a) fun _ => b) isEmptyElim)
        (Sum.rec isEmptyElim fun _ => w)) := by
    refine Bordism.isSymmetry_comp hV₁.source_left hV₁.agreesAlong_left (U := fun _ => U₁)
      hVa.exists_isBundleMap (Sum.rec (fun j => ?_) isEmptyElim)
      (Sum.rec isEmptyElim fun _ => ⟨1, fun _ p hp => ?_⟩)
    · obtain ⟨r₀, h9⟩ := hVa.exists_incoming j
      refine ⟨max r₀ 0, fun g p hp => ?_⟩
      have hp' := max_lt_iff.1 (lt_neg.1 hp)
      exact (congrArg U₁ (hV₁.incoming_inl j p (neg_pos.1 hp'.2))).symm.trans
        (h9 g p (lt_neg.1 hp'.1))
    · refine (hU₁' (p := f₁ (W.outgoing (.inr ()) p)) ?_).trans ((htw ()).2 p.2).symm
      have h9 : 0 < (1 + p.1)⁻¹ := inv_pos.2 (by linarith)
      have h10 : (1 + p.1)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
      rw [h7.outgoing (.inr ()) p hp]
      refine le_of_le_of_eq ?_ (hcp _ (hcs.ge ⟨⟨?_, ?_⟩, mem_univ _⟩)).symm
      all_goals simp only
      all_goals linarith
  -- the generators
  have hd (N : ModTwoSlice) (x : N.datum.Symmetries Unit) (hx : ∀ g, (x.isTurn g).IsInner) :
      x.Detects :=
    x.detects_of_isInner hx (N.exists_isSmoothTerm_detects.imp fun _ h => ⟨h.1, h.2.2⟩)
  obtain ⟨hB₂⟩ := hB₂
  have : Nonempty B.Generator := ⟨default⟩
  have hbi : (b.isTurn ()).IsInner := by_contra fun h => b.perm_ne h default (Subsingleton.elim _ _)
  obtain ⟨v₀, hv₀, hv⟩ := exists_mem_gaugeGroup_dual (F' := A.datum.bundle) (hu.source_eq false)
    (hΨ.agreesAlong false) hξ.neg (fun s => by simpa using h1 s) (hy.isCoveredAt (.inl ()))
      (hy.map_mul (.inl ())) ha
  exact .of_crossing hC hV₁ hV₂ hV hZ₁ hL hZX hX hZ₂ hR hZX' hX' (U₁ := U₁) (U₂ := U₂)
    (fun x q => (i₁ x).apply_symm_apply _) hW hW' hLa hRa hV₂a hVa
    ⟨haD, hd A a' fun g => (hta g).1, hd B b fun _ => hbi, hd B b' fun g => (htb g).1, hκD,
      hd C w fun g => (htw g).1⟩
    (w.perm_eq_one (htw ()).1) (a'.perm_eq_one (hta ()).1) (a.involutive_perm hv₀ hv) ha'
    (A.differential_perm a ()) (A.exists_boundary_boundary hA₂) (fun _ _ => Subsingleton.elim _ _)
    (fun s t => (eq_or_ne t s).imp id (hK₂ s t).1) fun s => (hK₂ s _).2 rfl

end FurtherProofs.Orbifold
