/-
Classes with coefficients in `ZMod 2` as signs.
-/
import Mathlib.Data.ZMod.IntUnitsPower
import Mathlib.Topology.Subpath
import Canon.Lemmas.GaugeAnalysis.ExcisionDuals

/-!
# Classes as signs

A class with coefficients in `ZMod 2` which vanishes near each point of an open set is given there
by signs: it vanishes on a smaller open set when this has a function whose changes near each point
are the signs.

## Main results

* `FarTopology.Excision.exists_pathValues`: values of a class on paths.
* `FarTopology.Excision.exists_classSigns`: the signs of a class.
* `FarTopology.Excision.vanishesOn_range`: classes vanish on simply connected subspaces.
-/

open Set Filter Topology GaugeAnalysis.Excision

namespace FarTopology.Excision

variable {M : Type*} [TopologicalSpace M]

variable (M) in
/-- **Classes have values on paths**, which add under composition. -/
theorem exists_pathValues : ∃ v : signClasses M → ∀ x y : M, Path x y → ZMod 2,
    (∀ s t x y q, v (s + t) x y q = v s x y q + v t x y q) ∧
    (∀ s x y q r, Path.Homotopic q r → v s x y q = v s x y r) ∧
    (∀ s x y z q r, v s x z (Path.trans q r) = v s x y q + v s y z r) ∧
    ∀ s x γ, v s x x γ = s.1 x γ := by
  let b (x : M) : M := (Quotient.mk (pathSetoid M) x).out
  have hb {x y : M} (q : Path x y) : b x = b y :=
    congrArg Quotient.out (Quotient.sound (s := pathSetoid M) ⟨q⟩)
  let W (x : M) : Path (b x) x := (Quotient.mk_out (s := pathSetoid M) x).somePath
  have key (s : signClasses M) {a a' a'' x y z : M} (h : a = a') (h' : a' = a'') (p : Path a x)
      (p' : Path a' y) (p'' : Path a'' z) (q : Path x y) (r : Path y z) :
      s.1 a ((p.trans (q.trans r)).trans (p''.symm.cast rfl (h.trans h'))) =
        s.1 a ((p.trans q).trans (p'.symm.cast rfl h)) +
          s.1 a' ((p'.trans r).trans (p''.symm.cast rfl h')) := by
    subst h h'
    rw [← s.2.2.1]
    refine s.2.1 _ _ _ (Path.Homotopic.Quotient.exact ?_)
    simp only [Path.cast_rfl_rfl, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p').symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  exact ⟨fun s x y q => s.1 (b x) (((W x).trans q).trans ((W y).symm.cast rfl (hb q))),
    fun _ _ _ _ _ => rfl, fun s x y q r h => s.2.1 _ _ _
      (((Path.Homotopic.refl _).hcomp h).hcomp (Path.Homotopic.refl _)),
    fun s x y z q r => key s (hb q) (hb r) (W x) (W y) (W z) q r,
    fun s x γ => s.2.2.2 _ _ (W x) γ⟩

/-- Values of paths which add and vanish on the loops in a set are there the changes of a sign. -/
theorem exists_potential {v : ∀ x y : M, Path x y → ZMod 2}
    (hv : ∀ x y z (q : Path x y) (r : Path y z), v x z (q.trans r) = v x y q + v y z r)
    {N : Set M} (h : ∀ x (γ : Path x x), range γ ⊆ N → v x x γ = 0) :
    ∃ ε : M → ℤˣ, ∀ x y (q : Path x y), range q ⊆ N → ε y = ε x * (-1) ^ v x y q := by
  classical
  have h1 {x y} {q r : Path x y} (hq : range q ⊆ N) (hr : range r ⊆ N) : v x y q = v x y r := by
    have h2 {q : Path x y} (hq : range q ⊆ N) : v x y q + v y x r.symm = 0 := by
      rw [← hv]
      exact h x _ (by rw [Path.trans_range, Path.symm_range]; exact union_subset hq hr)
    exact add_right_cancel ((h2 hq).trans (h2 hr).symm)
  let b (y : M) : M := if h : (pathComponentIn N y).Nonempty then h.some else y
  have hb {y} (hy : y ∈ N) : JoinedIn N y (b y) := by
    have h : (pathComponentIn N y).Nonempty := ⟨y, mem_pathComponentIn_self hy⟩
    simp only [b, dif_pos h]
    exact h.some_mem
  have hbb {x y} (h : JoinedIn N x y) : b y = b x := by
    have h0 : (pathComponentIn N x).Nonempty := ⟨y, h⟩
    simp only [b, pathComponentIn_congr h, dif_pos h0]
  refine ⟨fun y => if hy : y ∈ N then (-1) ^ v y (b y) (hb hy).somePath else 1,
    fun x y q hq => ?_⟩
  have hx : x ∈ N := hq ⟨0, q.source⟩
  have hy : y ∈ N := hq ⟨1, q.target⟩
  have h2 := h1 (q := q.trans (hb hy).somePath)
    (r := (hb hx).somePath.cast rfl (hbb ⟨q, fun t => hq ⟨t, rfl⟩⟩)) (by
      rw [Path.trans_range]
      exact union_subset hq (range_subset_iff.2 (hb hy).somePath_mem))
    (range_subset_iff.2 (hb hx).somePath_mem)
  have h3 {x y z : M} (q : Path x y) (hz : z = y) : v x z (q.cast rfl hz) = v x y q := by
    subst hz
    rfl
  rw [hv, h3] at h2
  simp only [dif_pos hx, dif_pos hy]
  rw [← uzpow_add, ← h2, add_right_comm, CharTwo.add_self_eq_zero, zero_add]

/-- **Classes as signs.**  The classes which vanish near each point of an open set are given there
by signs, which multiply when classes are added: a class vanishes on a smaller open set if that has
a function whose changes near each point are the signs of the class. -/
theorem exists_classSigns [LocallyPathConnectedSpace M] {R : Set M} (hR : IsOpen R)
    (hs : ∀ m ∈ R, ∃ V ∈ 𝓝 m, ∀ s : signClasses M, VanishesOn s V) :
    ∃ σ : signClasses M → M → M → ℤˣ, (∀ s t m z, σ (s + t) m z = σ s m z * σ t m z) ∧
      (∀ s, ∀ m ∈ R, ∀ᶠ m' in 𝓝 m, ∀ᶠ z in 𝓝 m', σ s m z = σ s m m' * σ s m' z) ∧
      ∀ s N, IsOpen N → N ⊆ R → ((∃ ε : M → ℤˣ, ∀ m ∈ N, ∀ᶠ z in 𝓝 m, ε z = ε m * σ s m z) ↔
        VanishesOn s N) := by
  classical
  obtain ⟨v, hva, hv, hvt, hvl⟩ := exists_pathValues M
  choose! V hV hVs using hs
  let σ (s : signClasses M) (m z : M) : ℤˣ :=
    if h : JoinedIn (V m) m z then (-1) ^ v s m z h.somePath else 1
  have hσ (s : signClasses M) {m : M} (hm : m ∈ R) {z : M} (q : Path m z) (hq : range q ⊆ V m) :
      σ s m z = (-1) ^ v s m z q := by
    obtain ⟨ε, hε⟩ := exists_potential (hvt s) fun x γ hγ => (hvl s x γ).trans (hVs m hm s x γ hγ)
    have h : JoinedIn (V m) m z := ⟨q, range_subset_iff.1 hq⟩
    have h1 := hε _ _ h.somePath (range_subset_iff.2 h.somePath_mem)
    exact (dif_pos h).trans (mul_left_cancel (h1.symm.trans (hε _ _ q hq)))
  have hpath {m : M} {O : Set M} (hO : O ∈ 𝓝 m) : ∀ᶠ z in 𝓝 m, ∃ q : Path m z, range q ⊆ O := by
    obtain ⟨U, ⟨hU, hUc⟩, hUO⟩ := (LocallyPathConnectedSpace.path_connected_basis m).mem_iff.1 hO
    filter_upwards [hU] with z hz
    obtain ⟨q, hq⟩ := hUc.joinedIn m (mem_of_mem_nhds hU) z hz
    exact ⟨q, range_subset_iff.2 fun t => hUO (hq t)⟩
  refine ⟨σ, fun s t m z => ?_, fun s m hm => ?_, fun s N hN hNR =>
    ⟨fun ⟨ε, hε⟩ x γ hγ => ?_, fun h => ?_⟩⟩
  · by_cases h : JoinedIn (V m) m z
    · simp only [σ, dif_pos h, hva, uzpow_add]
    · simp [σ, dif_neg h]
  · filter_upwards [hR.mem_nhds hm, eventually_mem_nhds_iff.2 (hV m hm), hpath (hV m hm)]
      with m' h1 h2 ⟨p, hp⟩
    filter_upwards [hpath (inter_mem h2 (hV m' h1))] with z ⟨q, hq⟩
    rw [hσ s hm (p.trans q) (by
      rw [Path.trans_range]
      exact union_subset hp (hq.trans inter_subset_left)), hσ s hm p hp,
      hσ s h1 q (hq.trans inter_subset_right), hvt, uzpow_add]
  · have h1 : IsLocallyConstant fun t => ε (γ t) * (-1) ^ v s _ _ (γ.subpath 0 t) := by
      refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun t₀ => ?_
      have hm := hNR (hγ ⟨t₀, rfl⟩)
      have h2 : ∀ᶠ t in 𝓝 t₀, uIcc t₀ t ⊆ γ ⁻¹' V (γ t₀) :=
        tendsto_smallSets_iff.1 (tendsto_const_nhds.uIcc tendsto_id) _
          (γ.continuous.continuousAt (hV _ hm))
      filter_upwards [γ.continuous.continuousAt.eventually (hε (γ t₀) (hγ ⟨t₀, rfl⟩)), h2]
        with t h3 h4
      rw [h3, hσ s hm (γ.subpath t₀ t) (by
        rw [Path.range_subpath]
        exact image_subset_iff.2 h4), ← hv _ _ _ _ _ ⟨Path.Homotopy.subpathTransSubpath γ 0 t₀ t⟩,
        hvt, uzpow_add, mul_comm (_ ^ _), mul_assoc, ← mul_assoc (_ ^ _), Int.units_mul_self,
        one_mul]
    have h2 := h1.apply_eq_of_preconnectedSpace 0 1
    have hcast {a b a' b' : M} (q : Path a b) (ha : a' = a) (hb : b' = b) :
        v s a' b' (q.cast ha hb) = v s a b q := by
      subst ha hb
      rfl
    beta_reduce at h2
    rw [Path.subpath_self, hvl, apply_refl, Path.subpath_zero_one, hcast, hvl, γ.source, γ.target,
      uzpow_zero, mul_one, left_eq_mul] at h2
    exact (by decide : ∀ a : ZMod 2, (-1 : ℤˣ) ^ a = 1 → a = 0) _ h2
  · obtain ⟨ε, hε⟩ := exists_potential (hvt s) fun x γ hγ => (hvl s x γ).trans (h x γ hγ)
    refine ⟨ε, fun m hm => ?_⟩
    filter_upwards [hpath (inter_mem (hN.mem_nhds hm) (hV m (hNR hm)))] with z ⟨q, hq⟩
    rw [hε _ _ q (hq.trans inter_subset_left), hσ s (hNR hm) q (hq.trans inter_subset_right)]

/-- A class vanishes on simply connected subspaces. -/
theorem vanishesOn_range {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] {e : X → M}
    (he : IsEmbedding e) (s : signClasses M) : VanishesOn s (range e) := fun x γ hγ => by
  obtain ⟨a, rfl⟩ : x ∈ range e := hγ ⟨0, γ.source⟩
  have h1 (t) : e (he.toHomeomorph.symm ⟨γ t, hγ ⟨t, rfl⟩⟩) = γ t :=
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨γ t, hγ ⟨t, rfl⟩⟩)
  let δ : Path a a := ⟨⟨fun t => he.toHomeomorph.symm ⟨γ t, hγ ⟨t, rfl⟩⟩, by fun_prop⟩,
    he.injective ((h1 0).trans γ.source), he.injective ((h1 1).trans γ.target)⟩
  rw [apply_congr s γ (δ.map he.continuous) fun t => (h1 t).symm]
  exact apply_eq_zero_of_homotopic s
    ((SimplyConnectedSpace.paths_homotopic δ (Path.refl a)).map ⟨e, he.continuous⟩)

end FarTopology.Excision
