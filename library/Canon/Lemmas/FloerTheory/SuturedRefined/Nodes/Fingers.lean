/-
Fingers of circles toward a connected closed set that they do not enter.
-/
import Canon.Lemmas.FloerAnalysis.ISO.CircleWitness

/-!
# Fingers toward a cap

Let a connected closed set `X`, say the cap of a capped surface, miss some cuts whose complement
is connected, and let `U` be a neighbourhood of it.  An ambient isotopy with compact support off
`X` carries the cuts to ones such that, for every cut and each sign, a path in `U` from a given
point of `X` crosses that cut once with this sign and no other.  The ends of these paths are a
witness against every system that misses `U`, and all circles on the way stay off `X`.

## Main results

* `FarFloer.Sutured.Nodes.exists_finger_off_connected`: one finger.
* `FarFloer.Sutured.Nodes.exists_fingers_off_connected`: all of them.
* `FarFloer.Sutured.Nodes.exists_fingers_isCircleWitness_off_connected`: the witness for circles.
-/

open Set Filter Topology Manifold3 FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Sutured.Nodes

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  [LocallyPathConnectedSpace M] {ι : Type*} [Fintype ι]

/-- **One finger off a connected closed set.**  An isotopy with compact support that misses the
connected closed set `X` and the finite set `P` drags a point next to a cut to a point `q` of the
open neighbourhood `U` of `X`, so that a path in `U` from `b` to `q` crosses the moved cut once
with a given sign and no other moved cut. -/
theorem exists_finger_off_connected (hE : 1 < Module.rank ℝ E) (F : CutFamily M ι)
    {X P U : Set M} {b : M} (hX : IsClosed X) (hXp : IsPreconnected X) (hb : b ∈ X)
    (hP : P.Finite) (hPX : Disjoint P X) (hd : Disjoint (X ∪ P) F.union)
    (hconn : IsPreconnected F.unionᶜ) (hU : IsOpen U) (hXU : X ⊆ U) (hUF : Disjoint U F.union)
    (i : ι) {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ L : Set M, IsCompact L ∧ Disjoint L (X ∪ P) ∧
      ∃ (D : AmbientIsotopy I (X ∪ P ∪ Lᶜ)) (q : M), q ∉ X ∪ P ∧ D.back 1 q ∉ F.union ∧ q ∈ U ∧
        ∃ γ : Path b q, (∀ t, γ t ∈ U) ∧ crossing ((F.comap (D.back 1)).isCut i) γ = e ∧
          ∀ j, j ≠ i → crossing ((F.comap (D.back 1)).isCut j) γ = 0 := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hN : IsClosed (X ∪ P) := hX.union hP.isClosed
  obtain ⟨a, q₀, haN, haF, -, hq₀F, σ', hσ, hσi, hσj⟩ := exists_crossing_path F hN hd i he
  -- off the cuts and the finite set the surface is connected
  set T := F.unionᶜ \ P
  have hTo : IsOpen T := F.isClosed_union.isOpen_compl.sdiff hP.isClosed
  have hT : IsPreconnected T := Manifold.isPreconnected_diff_finite (I := I) hE
    F.isClosed_union.isOpen_compl hconn (fun _ _ => BoundarylessManifold.isInteriorPoint (I := I))
    hP
  have hbT : b ∈ T :=
    ⟨fun h => disjoint_left.1 hd (Or.inl hb) h, fun h => disjoint_left.1 hPX h hb⟩
  set W := connectedComponentIn (T \ X) a
  have haTX : a ∈ T \ X := ⟨⟨haF, fun h => haN (Or.inr h)⟩, fun h => haN (Or.inl h)⟩
  have hWo : IsOpen W := (hTo.sdiff hX).connectedComponentIn
  -- the part of `U` that is joined to `X`
  set U₁ := connectedComponentIn U b
  have hU₁o : IsOpen U₁ := hU.connectedComponentIn
  have hXU₁ : X ⊆ U₁ := hXp.subset_connectedComponentIn hb hXU
  obtain ⟨q, hqW, hqU⟩ : (W ∩ U₁).Nonempty := by
    by_contra! hne
    have hcl : Disjoint (closure W) U₁ :=
      (disjoint_left.2 fun x hx hxU => (hne.subset ⟨hx, hxU⟩ : x ∈ (∅ : Set M))).closure_left hU₁o
    have hTW : T ⊆ W := hT.subset_of_closure_inter_subset hWo
      ⟨a, haTX.1, mem_connectedComponentIn haTX⟩ fun x ⟨hxc, hxT⟩ => by
        have hxX : x ∉ X := fun h => disjoint_left.1 hcl hxc (hXU₁ h)
        obtain ⟨y, hy, hyW⟩ := mem_closure_iff.1 hxc _ (hTo.sdiff hX).connectedComponentIn
          (mem_connectedComponentIn (show x ∈ T \ X from ⟨hxT, hxX⟩))
        show x ∈ connectedComponentIn (T \ X) a
        rw [connectedComponentIn_eq hyW, ← connectedComponentIn_eq hy]
        exact mem_connectedComponentIn ⟨hxT, hxX⟩
    exact (connectedComponentIn_subset _ _ (hTW hbT)).2 hb
  have hU₁ : IsPathConnected U₁ := hU₁o.isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 (hXU hb))
  have hWp : IsPathConnected W := hWo.isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 haTX)
  have hbq : JoinedIn U₁ b q := hU₁.joinedIn b (hXU₁ hb) q hqU
  have hqa : JoinedIn W q a := hWp.joinedIn q hqW a (mem_connectedComponentIn haTX)
  set γ := hbq.somePath
  set η := hqa.somePath
  have hηT : ∀ t, η t ∈ T \ X := fun t => connectedComponentIn_subset _ _ (hqa.somePath_mem t)
  have hδ : range (η.trans σ').symm ⊆ (X ∪ P)ᶜ := by
    rw [Path.symm_range, Path.trans_range]
    refine union_subset (range_subset_iff.2 fun t => ?_) (range_subset_iff.2 fun t => (hσ t).1)
    exact fun h => h.elim (hηT t).2 (hηT t).1.2
  obtain ⟨L, hL, hδL, hLN⟩ := exists_compact_between (isCompact_range (η.trans σ').symm.continuous)
    hN.isOpen_compl hδ
  obtain ⟨Δ⟩ := exists_drag (I := I) isOpen_interior (η.trans σ').symm (W := interior L)
    fun t => hδL (mem_range_self t)
  let D : AmbientIsotopy I (X ∪ P ∪ Lᶜ) :=
    { map := Δ.map
      contMDiff_map := Δ.contMDiff_map
      contMDiff_symm := Δ.contMDiff_symm
      map_zero := Δ.map_zero
      map_eq_self := fun t z hz => Δ.map_of_notMem t z fun h =>
        hz.elim (fun hz => hLN (interior_subset h) hz) fun hz => hz (interior_subset h) }
  have hback : D.back 1 q = q₀ := by
    rw [← Δ.map_one]
    exact D.back_one_map q₀
  have hγU : ∀ t, γ t ∈ U := fun t => connectedComponentIn_subset _ _ (hbq.somePath_mem t)
  have hqN : q ∉ X ∪ P := by
    have h := hηT 0
    rw [η.source] at h
    exact fun hq => hq.elim h.2 h.1.2
  refine ⟨L, hL, disjoint_left.2 fun x hx => hLN hx, D, q, hqN, hback.symm ▸ hq₀F,
    by simpa using hγU 1, γ, hγU, ?_⟩
  have key : ∀ j, crossing ((F.comap (D.back 1)).isCut j) γ = crossing (F.isCut j) σ' := by
    intro j
    have h3 : crossing (F.isCut j) γ = 0 :=
      crossing_eq_zero _ _ fun t h => disjoint_left.1 hUF (hγU t) (F.mem_union.2 ⟨j, h⟩)
    have h4 : crossing (F.isCut j) η = 0 :=
      crossing_eq_zero _ _ fun t h => (hηT t).1.1 (F.mem_union.2 ⟨j, h⟩)
    rw [crossing_comap_drag F D Δ (fun _ => rfl) (Or.inl (Or.inl hb)) γ j, crossing_symm,
      crossing_trans, h3, h4, zero_add, zero_sub, neg_neg]
  exact ⟨(key i).trans hσi, fun j hj => (key j).trans (hσj j hj)⟩

/-- **Fingers for every cut and sign off a connected closed set**, with compact support off this
set and a finite one. -/
theorem exists_fingers_off_connected (hE : 1 < Module.rank ℝ E) (F : CutFamily M ι)
    {X P U : Set M} {b : M} (hX : IsClosed X) (hXp : IsPreconnected X) (hb : b ∈ X)
    (hP : P.Finite) (hPX : Disjoint P X) (hd : Disjoint (X ∪ P) F.union)
    (hconn : IsPreconnected F.unionᶜ) (hU : IsOpen U) (hXU : X ⊆ U) (hUF : Disjoint U F.union) :
    ∃ (A : AmbientIsotopy I (X ∪ P)) (Q : Set M), Q.Finite ∧ Q ⊆ U ∧ Disjoint Q (X ∪ P) ∧
      Disjoint Q (F.comap (A.back 1)).union ∧
      ∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ y ∈ Q, ∃ γ : Path b y, (∀ t, γ t ∈ U) ∧
        crossing ((F.comap (A.back 1)).isCut i) γ = e ∧
        ∀ j, j ≠ i → crossing ((F.comap (A.back 1)).isCut j) γ = 0 := by
  classical
  let sgn : Bool → ℝ := fun s => if s then 1 else -1
  suffices h : ∀ s : Finset (ι × Bool), ∃ L : Set M, IsCompact L ∧ Disjoint L X ∧
      ∃ (A : AmbientIsotopy I (X ∪ P ∪ Lᶜ)) (Q : Set M), Q.Finite ∧ Q ⊆ U ∧
        Disjoint Q (X ∪ P) ∧ Disjoint Q (F.comap (A.back 1)).union ∧
        ∀ k ∈ s, ∃ y ∈ Q, ∃ γ : Path b y, (∀ t, γ t ∈ U) ∧
          crossing ((F.comap (A.back 1)).isCut k.1) γ = sgn k.2 ∧
          ∀ j, j ≠ k.1 → crossing ((F.comap (A.back 1)).isCut j) γ = 0 by
    obtain ⟨L, -, -, A, Q, hQ, hQU, hQP, hQF, h⟩ := h Finset.univ
    refine ⟨A.restrict subset_union_left, Q, hQ, hQU, hQP, hQF, fun i e he => ?_⟩
    rcases he with rfl | rfl
    · exact h (i, true) (Finset.mem_univ _)
    · exact h (i, false) (Finset.mem_univ _)
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨∅, isCompact_empty, empty_disjoint _, AmbientIsotopy.refl, ∅, finite_empty,
      empty_subset _, by simp, by simp, by simp⟩
  | insert k s _ ih =>
    obtain ⟨L₁, hL₁, hL₁X, A, Q, hQ, hQU, hQP, hQF, hw⟩ := ih
    set F' := F.comap (A.back 1)
    -- the neighbourhood left untouched
    have hfix : ∀ z ∉ L₁, A.back 1 z = z := fun z hz => A.back_eq_self 1 (Or.inr hz)
    have hU'F : Disjoint (U ∩ L₁ᶜ) F'.union := disjoint_left.2 fun z hz h => by
      rw [F.union_comap, mem_preimage, hfix z hz.2] at h
      exact disjoint_left.1 hUF hz.1 h
    have hdis : Disjoint (X ∪ (P ∪ Q)) F'.union := by
      rw [← union_assoc]
      refine disjoint_union_left.2 ⟨disjoint_left.2 fun z hz h => ?_, hQF⟩
      rw [F.union_comap, mem_preimage, A.back_eq_self 1 (Or.inl hz)] at h
      exact disjoint_left.1 hd hz h
    have hconn' : IsPreconnected F'.unionᶜ := by
      rw [F.union_comap, ← preimage_compl]
      exact (A.back 1).isPreconnected_preimage.2 hconn
    have hsgn : sgn k.2 = 1 ∨ sgn k.2 = -1 := by cases k.2 <;> simp [sgn]
    obtain ⟨L₂, hL₂, hL₂d, D, q, hqN, hqF, hqU, γ, hγU, hγi, hγj⟩ :=
      exists_finger_off_connected (I := I) hE F' hX hXp hb (hP.union hQ)
        (disjoint_union_left.2 ⟨hPX, hQP.mono_right subset_union_left⟩) hdis hconn'
        (hU.inter hL₁.isClosed.isOpen_compl)
        (subset_inter hXU fun z hz hzL => disjoint_left.1 hL₁X hzL hz) hU'F k.1 hsgn
    have hL : X ∪ P ∪ (L₁ ∪ L₂)ᶜ ⊆ X ∪ P ∪ L₁ᶜ ∧
        X ∪ P ∪ (L₁ ∪ L₂)ᶜ ⊆ X ∪ (P ∪ Q) ∪ L₂ᶜ :=
      ⟨union_subset_union_right _ (compl_subset_compl.2 subset_union_left),
        union_subset_union (union_subset_union_right _ subset_union_left)
          (compl_subset_compl.2 subset_union_right)⟩
    obtain ⟨B, hB⟩ := (A.restrict hL.1).exists_trans hL.2 D
    have hfun : ∀ j, (F.comap (B.back 1)).cut j = (F'.comap (D.back 1)).cut j :=
      fun j => funext fun z => congrArg (F.cut j) (hB z).2
    refine ⟨L₁ ∪ L₂, hL₁.union hL₂,
      disjoint_union_left.2 ⟨hL₁X, hL₂d.mono_right subset_union_left⟩, B, insert q Q,
      hQ.insert q, insert_subset hqU.1 hQU, disjoint_left.2 fun z hz hzP => ?_,
      disjoint_left.2 fun z hz hzF => ?_, fun k' hk' => ?_⟩
    · rcases hz with rfl | hz
      · exact hqN (union_subset_union_right X subset_union_left hzP)
      · exact disjoint_left.1 hQP hz hzP
    · rw [F.union_comap, mem_preimage, (hB z).2] at hzF
      rcases hz with rfl | hz
      · rw [F.union_comap] at hqF
        exact hqF hzF
      · rw [D.back_eq_self 1 (Or.inl (Or.inr (Or.inr hz)))] at hzF
        exact disjoint_left.1 hQF hz (by rw [F.union_comap]; exact hzF)
    · rcases Finset.mem_insert.1 hk' with rfl | hk'
      · refine ⟨q, mem_insert _ _, γ, fun t => (hγU t).1, ?_, fun j hj => ?_⟩
        · rw [crossing_congr _ ((F'.comap (D.back 1)).isCut k'.1) (hfun _) γ]
          exact hγi
        · rw [crossing_congr _ ((F'.comap (D.back 1)).isCut j) (hfun _) γ]
          exact hγj j hj
      · obtain ⟨y', hy', γ', hγ', h1, h2⟩ := hw k' hk'
        have hkeep : ∀ j, crossing ((F.comap (B.back 1)).isCut j) γ' =
            crossing (F'.isCut j) γ' := fun j => by
          refine (crossing_congr ((F.comap (B.back 1)).isCut j)
            ((F'.comap (D.back 1)).isCut j) (hfun j) γ').trans ?_
          exact crossing_comp_eq_self (e := D.back) D.continuous_back D.back_zero (F'.isCut j)
            (fun t => D.back_eq_self t (Or.inl (Or.inl hb)))
            (fun t => D.back_eq_self t (Or.inl (Or.inr (Or.inr hy')))) γ'
        exact ⟨y', mem_insert_of_mem _ hy', γ', hγ', (hkeep _).trans h1,
          fun j hj => (hkeep j).trans (h2 j hj)⟩

end Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {n : ℕ} {a : Fin n → Circle → S} {b X P U : Set S}

omit [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] in
/-- A set whose components all meet a connected part of it is connected. -/
theorem isPreconnected_of_forall_exists_mem {W : Set S} (hXp : IsPreconnected X) (hXW : X ⊆ W)
    (hbX : b ⊆ X) (h : ∀ x ∈ W, ∃ y ∈ b, y ∈ connectedComponentIn W x) : IsPreconnected W := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨u, hu, hux⟩ := h x hx
  obtain ⟨v, hv, hvy⟩ := h y hy
  have hv' : v ∈ connectedComponentIn W u :=
    hXp.subset_connectedComponentIn (hbX hu) hXW (hbX hv)
  refine ⟨connectedComponentIn W x, connectedComponentIn_subset _ _, mem_connectedComponentIn hx,
    ?_, isPreconnected_connectedComponentIn⟩
  rw [connectedComponentIn_eq hux, connectedComponentIn_eq hv', ← connectedComponentIn_eq hvy]
  exact mem_connectedComponentIn hy

/-- **Fingers of circles off a connected closed set.**  Circles that miss the connected closed
set `X`, with a base point in each component of their complement, move off `X` and a finite set
so that finitely many points of a neighbourhood `U` of `X` are a witness against every system
that misses `U` and has a base point in each component of its complement. -/
theorem exists_fingers_isCircleWitness_off_connected (hX : IsClosed X) (hXp : IsPreconnected X)
    (hbX : b ⊆ X) (hb : b.Nonempty) (hP : P.Finite) (hPX : Disjoint P X)
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (haP : Disjoint (X ∪ P) (circleSet a))
    (hcomp : ∀ x ∉ circleSet a, ∃ y ∈ b, y ∈ connectedComponentIn (circleSet a)ᶜ x)
    (hU : IsOpen U) (hXU : X ⊆ U) :
    ∃ (a' : Fin n → Circle → S) (T : Set S), T.Finite ∧ T ⊆ U ∧ Disjoint T (X ∪ P) ∧
      Disjoint T (circleSet a') ∧ IsSmoothCircleIsotopy (X ∪ P) a a' ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a' i)) ∧
      (Pairwise fun i j => Disjoint (range (a' i)) (range (a' j))) ∧
      ∀ {m : ℕ} (c : Fin m → Circle → S),
        (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) →
        (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) → Disjoint U (circleSet c) →
        (∀ x ∉ circleSet c, ∃ y ∈ b, y ∈ connectedComponentIn (circleSet c)ᶜ x) →
        IsCircleWitness b T a' c := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hE : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  obtain ⟨x₀, hx₀⟩ := hb
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles ha had
  have hFu : F.union = circleSet a := union_eq_circleSet (congrArg range (funext hF))
  have hconn : IsPreconnected F.unionᶜ := by
    rw [hFu]
    exact isPreconnected_of_forall_exists_mem hXp
      (fun x hx h => disjoint_left.1 haP (Or.inl hx) h) hbX hcomp
  obtain ⟨B, T, hT, hTU, hTP, hTF, h⟩ := exists_fingers_off_connected (I := 𝓘(ℝ, ℂ)) hE F hX hXp
    (hbX hx₀) hP hPX (by rwa [hFu]) hconn (hU.inter F.isClosed_union.isOpen_compl)
    (subset_inter hXU fun x hx => by rw [hFu]; exact fun h => disjoint_left.1 haP (Or.inl hx) h)
    (disjoint_compl_left.mono_left inter_subset_right)
  set a' : Fin n → Circle → S := fun i u => B.map 1 (a i u) with ha'
  have hcurve : ∀ i, (F.comap (B.back 1)).curve i = range (a' i) := fun i => by
    show B.back 1 ⁻¹' F.curve i = _
    rw [hF i]
    ext x
    refine ⟨fun ⟨u, hu⟩ => ⟨u, ?_⟩, fun ⟨u, hu⟩ => ⟨u, ?_⟩⟩
    · show B.map 1 (a i u) = x
      rw [hu, B.map_back_one]
    · show a i u = B.back 1 x
      rw [← hu]
      exact (B.back_one_map _).symm
  have hcurve' : range (F.comap (B.back 1)).curve = range (range ∘ a') :=
    congrArg range (funext hcurve)
  have hu : (F.comap (B.back 1)).union = circleSet a' := union_eq_circleSet hcurve'
  have hdis : ∀ t : ℝ, Pairwise fun i j =>
      Disjoint (range fun u => B.map t (a i u)) (range fun u => B.map t (a j u)) :=
    fun t i j hij => by
      simp only [range_comp' (B.map t)]
      exact disjoint_image_of_injective (B.map t).injective (had hij)
  have hoff : ∀ t : ℝ, ∀ y ∈ X ∪ P, ∀ i u, B.map t (a i u) ≠ y := fun t y hy i u h => by
    rw [← B.map_eq_self t y hy] at h
    exact disjoint_left.1 haP hy (mem_iUnion.2 ⟨i, u, (B.map t).injective h⟩)
  refine ⟨a', T, hT, fun x hx => (hTU hx).1, hTP, hu ▸ hTF, ⟨fun i p => B.map p.1 (a i p.2),
    fun i => B.contMDiff_map.comp (contMDiff_fst.prodMk ((ha i).contMDiff.comp contMDiff_snd)),
    congrArg range (funext fun i => by simp [B.map_zero, Function.comp_apply]), rfl,
    fun t _ => ⟨fun i => ⟨(ha i).diffeomorph_comp (B.map t), ?_⟩, hdis t⟩⟩,
    fun i => (ha i).diffeomorph_comp (B.map 1), hdis 1, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ hP'
    exact hoff t _ hP' i u rfl
  · intro m c hc hcd hUc hcc
    obtain ⟨G, hG⟩ := exists_cutFamily_of_circles hc hcd
    have hG' : range G.curve = range (range ∘ c) := congrArg range (funext hG)
    have hGu : G.union = circleSet c := union_eq_circleSet hG'
    refine ⟨disjoint_union_right.2 ⟨disjoint_union_left.2 ⟨?_, hu ▸ hTF⟩,
        disjoint_union_left.2 ⟨hUc.mono_left (hbX.trans hXU),
          hUc.mono_left fun x hx => (hTU hx).1⟩⟩,
      F.comap (B.back 1), G, hcurve', hG', isWitness_of_crossing (fun i e he => ?_) fun x hx => ?_⟩
    · refine disjoint_left.2 fun y hy h' => ?_
      obtain ⟨i, u, huy⟩ := mem_iUnion.1 h'
      exact hoff 1 y (Or.inl (hbX hy)) i u huy
    · obtain ⟨y, hy, γ, hγ, h1, h2⟩ := h i e he
      exact ⟨x₀, hx₀, y, hy, γ,
        fun t h' => disjoint_left.1 hUc (hγ t).1 (hGu ▸ h'), h1, h2⟩
    · rw [hGu] at hx ⊢
      obtain ⟨y, hy, hyx⟩ := hcc x hx
      have ho : IsOpen (circleSet c)ᶜ := hGu ▸ G.isClosed_union.isOpen_compl
      exact ⟨y, hy, (((ho.connectedComponentIn (x := x)).isConnected_iff_isPathConnected.1
        (isConnected_connectedComponentIn_iff.2 hx)).joinedIn y hyx x
        (mem_connectedComponentIn hx)).mono (connectedComponentIn_subset _ _)⟩

end FarFloer.Sutured.Nodes
