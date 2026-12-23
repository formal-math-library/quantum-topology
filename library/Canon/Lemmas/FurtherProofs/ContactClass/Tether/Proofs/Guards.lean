/-
Lemmas only: one guard for all partners of a system that miss a moved open set.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.LowerMoves
import Canon.Lemmas.FloerAnalysis.ISO.AmbientTransfer
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.WoundSystem
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.WindingOff

/-!
# Guards for all partners

Let a closed set `C` of the surface of a stage leave the complement of a system connected, and let
an open set `U` hold a path inside `C` from the basepoint to the frontier of `C`.  Fingers off `C`
wind the system in `U` (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Section 5).  Carried back by the inverse isotopy, the system stays in place and
`U` moves instead: one finite subset of the moved set guards the system and each partner that misses
this set.

## Main results

* `FurtherProofs.ContactClass.exists_guard_upper`: guards for all second systems.
* `FurtherProofs.ContactClass.exists_guard_lower`: guards for all first systems.
-/

open Set Function Topology Canon FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FloerTheory FloerAnalysis.MOV FloerAnalysis.Isotopy FloerAnalysis.SpinAdmissible
open HeegaardFloer.CurveFamily

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- Ambient isotopies of a set with the basepoint are based. -/
private theorem isBasedDiffeotopy {C : Set A.diagram.Surface} (hw : range A.diagram.w ⊆ C)
    (Ψ : AmbientIsotopy 𝓘(ℝ, ℂ) C) : IsBasedDiffeotopy A Ψ.map :=
  ⟨Ψ.contMDiff_map, Ψ.contMDiff_symm, Ψ.map_zero, fun t m => Ψ.map_eq_self t _ (hw ⟨m, rfl⟩)⟩

/-- The inverse isotopy carries the moved circles back. -/
private theorem carries_inv {C : Set A.diagram.Surface} (Ψ : AmbientIsotopy 𝓘(ℝ, ℂ) C)
    (c : Fin A.diagram.d → Circle → A.diagram.Surface) :
    Carries (Ψ.inv.map 1) (fun i => Ψ.map 1 ∘ c i) c := by
  refine congrArg range (funext fun i => ?_)
  rw [← range_comp]
  refine congrArg range (funext fun t => ?_)
  exact (Ψ.map 1).symm_apply_apply _

/-- **Fingers of a system** off a closed set, in an open set, that wind more often than the pairing
as a function of the coefficients on the system asks. -/
private theorem exists_fingers (hside : IsSide A.side)
    (o : _root_.Manifold.Orientation (𝓡 3) M.carrier)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier)
    {c : Fin A.diagram.d → Circle → A.diagram.Surface}
    (hc : IsSystem (range A.diagram.w) c) {C : Set A.diagram.Surface} (hC : IsClosed C)
    (hCc : IsPreconnected (C ∪ Manifold3.circleSet c)ᶜ) (hsub : ∀ i, ¬range (c i) ⊆ C)
    {U : Set A.diagram.Surface} (hU : IsOpen U) {w : A.diagram.Surface}
    (hq : ∃ q ∈ closure Cᶜ, JoinedIn (U ∩ (C \ Manifold3.circleSet c)) w q)
    {F : Set A.diagram.Surface} (hF : F.Finite) (hFc : Disjoint F (Manifold3.circleSet c)) :
    ∃ (Ψ : AmbientIsotopy 𝓘(ℝ, ℂ) (C ∪ F)) (Q : Set A.diagram.Surface)
      (G : CutFamily A.diagram.Surface (Fin A.diagram.d)) (h : (Fin A.diagram.d → ℤ) →+ ℝ)
      (K N : ℕ), Q.Finite ∧ Q ⊆ U ∧ Disjoint Q (Manifold3.circleSet fun i => Ψ.map 1 ∘ c i) ∧
      G.union = Manifold3.circleSet (fun i => Ψ.map 1 ∘ c i) ∧
      IsPairingFunction o (closure A.side) A.sideᶜ A.map G s h ∧
      (∀ v, |h v| ≤ K * ∑ i, |(v i : ℝ)|) ∧ K * A.diagram.d < N ∧ HasWindingPaths G w U Q N := by
  have hlc : LocallyConnectedSpace A.diagram.Surface :=
    ChartedSpace.locallyConnectedSpace ℂ A.diagram.Surface
  have hlp : LocallyPathConnectedSpace A.diagram.Surface :=
    ChartedSpace.locallyPathConnectedSpace ℂ A.diagram.Surface
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles hc.isSmoothEmbedding hc.disjoint
  have hGu : G.union = Manifold3.circleSet c := by
    simp only [CutFamily.union, Manifold3.circleSet, hG]
  obtain ⟨h, hh⟩ := exists_isPairingFunction hside G o s
  obtain ⟨K, hK⟩ := exists_nat_forall_abs_le h
  obtain ⟨O, Ψ, Q, -, hCO, hQ, -, hQG, hQU, hpaths⟩ := exists_windingFingers_off
    (I := 𝓘(ℝ, ℂ)) hrank G (C := C ∪ F) (hC.union hF.isClosed) (by
      rw [union_right_comm, compl_union, hGu]
      exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) hrank
        (hC.union (hGu ▸ G.isClosed_union)).isOpen_compl hCc
        (fun _ _ => BoundarylessManifold.isInteriorPoint) hF)
    (fun i => by
      obtain ⟨x, hx, hxC⟩ := not_subset.1 (hsub i)
      exact ⟨x, (hG i).ge hx, fun h => h.elim hxC fun hxF =>
        disjoint_left.1 hFc hxF (mem_iUnion.2 ⟨i, hx⟩)⟩)
    hU (x := w) (by
      obtain ⟨q, hq, hwq⟩ := hq
      refine ⟨q, ?_, hwq.mono fun z hz => ⟨hz.1, Or.inl hz.2.1, hGu ▸ hz.2.2⟩⟩
      rw [compl_union]
      exact closure_minimal ((dense_compl_of_finite 𝓘(ℝ, ℂ) hF).open_subset_closure_inter
        hC.isOpen_compl) isClosed_closure hq) (K * A.diagram.d + 1)
  have hu : (G.comap (Ψ.back 1)).union = Manifold3.circleSet fun i => Ψ.map 1 ∘ c i := by
    rw [G.union_comap, hGu, Manifold3.circleSet_comp]
    exact ((Ψ.map 1).toEquiv.image_eq_preimage_symm _).symm
  exact ⟨Ψ.restrict hCO, Q, G.comap (Ψ.back 1), h, K, _, hQ, hQU, hu ▸ hQG, hu,
    hh.congr fun v => exists_combo_comap_eq (F := G) Ψ.continuous_back Ψ.back_zero v, hK,
    Nat.lt_succ_self _, hpaths⟩

/-- **Guards for all second systems** that miss a moved open set. -/
theorem exists_guard_upper (hside : IsSide A.side) (f : Flavour)
    (o : _root_.Manifold.Orientation (𝓡 3) M.carrier)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier)
    {a : Fin A.diagram.d → Circle → A.diagram.Surface}
    (ha : IsSystem (range A.diagram.w) a) {C : Set A.diagram.Surface} (hC : IsClosed C)
    (hCa : IsPreconnected (C ∪ Manifold3.circleSet a)ᶜ) (hsub : ∀ i, ¬range (a i) ⊆ C)
    {U : Set A.diagram.Surface} (hU : IsOpen U)
    (hq : ∃ q ∈ closure Cᶜ, ∀ m, JoinedIn (U ∩ (C \ Manifold3.circleSet a)) (A.diagram.w m) q)
    {F : Set A.diagram.Surface} (hF : F.Finite) (hFa : Disjoint F (Manifold3.circleSet a)) :
    ∃ (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (C ∪ F)) (Q : Set A.diagram.Surface), Q.Finite ∧
      Q ⊆ Φ.map 1 '' U ∧
      (∀ b, A.IsSystemPair a b → Disjoint (Φ.map 1 '' U) (Manifold3.circleSet b) →
        IsGuard o f s A a b Q) := by
  obtain ⟨q, hq, hwq⟩ := hq
  set m₀ : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hw₀ := range_w A m₀
  obtain ⟨Ψ, Q, G, h, K, N, hQ, hQU, hQa, hG, hh, hK, hN, hpaths⟩ :=
    exists_fingers hside o s ha hC hCa hsub hU ⟨q, hq, hwq m₀⟩ hF hFa
  have hwC : range A.diagram.w ⊆ C ∪ F := by
    rintro _ ⟨m, rfl⟩
    exact Or.inl (hwq m).source_mem.2.1
  refine ⟨Ψ.inv, Ψ.inv.map 1 '' Q, hQ.image _, image_mono hQU, fun b g hb => ?_⟩
  have hb' : IsSystem {A.diagram.w m₀} fun i => Ψ.map 1 ∘ b i := by
    have h := (isotopy_comp (isBasedDiffeotopy hwC Ψ)
      (fun t x hx => Ψ.map_eq_self t x (hwC hx)) g.upper).1
    rwa [hw₀] at h
  have hUb : Disjoint U (Manifold3.circleSet fun i => Ψ.map 1 ∘ b i) := by
    rw [Manifold3.circleSet_comp]
    refine disjoint_left.2 ?_
    rintro _ hy ⟨x, hx, rfl⟩
    exact disjoint_left.1 hb ⟨_, hy, (Ψ.map 1).symm_apply_apply x⟩ hx
  obtain ⟨G', hG'⟩ := exists_cutFamily_of_circles hb'.isSmoothEmbedding hb'.disjoint
  have hGu' : G'.union = Manifold3.circleSet fun i => Ψ.map 1 ∘ b i := by
    simp only [CutFamily.union, Manifold3.circleSet, hG']
  exact (isGuard_of_isWindingWitness_lower (f := f) hG hGu' hh hK hN
    (disjoint_union_right.2 ⟨hQa, hUb.mono_left hQU⟩)
    (hw₀ ▸ hpaths.isWindingWitness hb' hGu' hUb)).map (isBasedDiffeotopy hwC Ψ.inv)
      (carries_inv Ψ a) (carries_inv Ψ b)

/-- **Guards for all first systems** that miss a moved open set. -/
theorem exists_guard_lower [ConnectedSpace M.carrier] (hside : IsSide A.side) (f : Flavour)
    (o : _root_.Manifold.Orientation (𝓡 3) M.carrier)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier)
    {b : Fin A.diagram.d → Circle → A.diagram.Surface}
    (hb : IsSystem (range A.diagram.w) b) {C : Set A.diagram.Surface} (hC : IsClosed C)
    (hCb : IsPreconnected (C ∪ Manifold3.circleSet b)ᶜ) (hsub : ∀ i, ¬range (b i) ⊆ C)
    {U : Set A.diagram.Surface} (hU : IsOpen U)
    (hq : ∃ q ∈ closure Cᶜ, ∀ m, JoinedIn (U ∩ (C \ Manifold3.circleSet b)) (A.diagram.w m) q)
    {F : Set A.diagram.Surface} (hF : F.Finite) (hFb : Disjoint F (Manifold3.circleSet b)) :
    ∃ (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (C ∪ F)) (Q : Set A.diagram.Surface), Q.Finite ∧
      Q ⊆ Φ.map 1 '' U ∧
      (∀ a, A.IsSystemPair a b → Disjoint (Φ.map 1 '' U) (Manifold3.circleSet a) →
        IsGuard o f s A a b Q) := by
  obtain ⟨q, hq, hwq⟩ := hq
  set m₀ : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hw₀ := range_w A m₀
  obtain ⟨Ψ, Q, G, h, K, N, hQ, hQU, hQb, hG, hh, hK, hN, hpaths⟩ :=
    exists_fingers hside o s hb hC hCb hsub hU ⟨q, hq, hwq m₀⟩ hF hFb
  have hwC : range A.diagram.w ⊆ C ∪ F := by
    rintro _ ⟨m, rfl⟩
    exact Or.inl (hwq m).source_mem.2.1
  refine ⟨Ψ.inv, Ψ.inv.map 1 '' Q, hQ.image _, image_mono hQU, fun a g ha => ?_⟩
  have hΨ := isBasedDiffeotopy hwC Ψ
  have hfix : ∀ t, ∀ x ∈ range A.diagram.w, Ψ.map t x = x := fun t x hx =>
    Ψ.map_eq_self t x (hwC hx)
  obtain ⟨hb', hiso⟩ := isotopy_comp hΨ hfix g.upper
  have g' : A.IsSystemPair (fun i => Ψ.map 1 ∘ a i) fun i => Ψ.map 1 ∘ b i :=
    isSystemPair_comp hΨ g hb' (g.upper_bounds.of_isotopy (fun x _ => (A.map_mem x).2) hiso)
      (carries_comp _ b)
  have ha' : IsSystem {A.diagram.w m₀} fun i => Ψ.map 1 ∘ a i := hw₀ ▸ g'.lower
  have hUa : Disjoint U (Manifold3.circleSet fun i => Ψ.map 1 ∘ a i) := by
    rw [Manifold3.circleSet_comp]
    refine disjoint_left.2 ?_
    rintro _ hy ⟨x, hx, rfl⟩
    exact disjoint_left.1 ha ⟨_, hy, (Ψ.map 1).symm_apply_apply x⟩ hx
  obtain ⟨G', hG'⟩ := exists_cutFamily_of_circles ha'.isSmoothEmbedding ha'.disjoint
  have hGu' : G'.union = Manifold3.circleSet fun i => Ψ.map 1 ∘ a i := by
    simp only [CutFamily.union, Manifold3.circleSet, hG']
  exact (isGuard_of_isWindingWitness (f := f) hside g' hGu' hG hh hK hN
    (disjoint_union_right.2 ⟨hUa.mono_left hQU, hQb⟩)
    (hw₀ ▸ hpaths.isWindingWitness ha' hGu' hUa)).map (isBasedDiffeotopy hwC Ψ.inv)
      (carries_inv Ψ a) (carries_inv Ψ b)

end FurtherProofs.ContactClass

end
