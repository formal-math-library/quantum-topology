/-
The multiplicities of the realisations of a family of walk rules are constant on a connected
space of parameters.
-/
import Canon.Lemmas.Grothendieck.RetractDecomposition
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.Semicontinuity
import Canon.Lemmas.KazhdanWenzl.BCD.HomCount
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Constancy of the multiplicities

The classes of the powers of the generating object have, as combinations of the classes of the
objects of the vertices, the numbers of walks as coefficients at every point. Multiplicities
that can only grow near a point therefore stay equal there.

* `TubaWenzl.WalkFamily.walks`: the numbers of walks from the root.
* `TubaWenzl.WalkFamily.Realisation.eventually_mult_eq`: multiplicities are locally constant.
* `TubaWenzl.WalkFamily.Realisation.mult_eq`: on a connected space of parameters all realisations
  have the same multiplicities.
-/

open scoped Topology

namespace TubaWenzl.WalkFamily

open CategoryTheory MonoidalCategory Limits TensorCat KazhdanWenzl

universe z w v u v' u'

variable {k : Type w} [Field k] [TopologicalSpace k] {G : Type z} [TopologicalSpace G]
  {F : ParamFamily k G} (W : WalkFamily F)

/-- The numbers of walks of `n` steps from the root to the vertices. -/
noncomputable def walks : ℕ → W.V →₀ ℕ
  | 0 => Finsupp.single W.root 1
  | n + 1 => (walks n).sum fun a l => ∑ b ∈ W.nbr a, Finsupp.single b l

/-- The number of walks of one step more, at one vertex. -/
theorem walks_succ_apply [DecidableEq W.V] (n : ℕ) (b : W.V) :
    W.walks (n + 1) b = ∑ a ∈ (W.walks n).support, if b ∈ W.nbr a then W.walks n a else 0 := by
  rw [walks, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- A vertex is reached in as many steps as its degree. -/
theorem walks_deg_pos (t : G) (a : W.V) : 0 < W.walks (W.deg a) a := by
  suffices ∀ n a, W.deg a = n → 0 < W.walks n a from this _ a rfl
  intro n
  induction n with
  | zero =>
    intro a ha
    have h : a = W.root := (W.vertex t).injective
      (((W.rule t).eq_root_of_deg (by rw [W.deg_eq, ha])).trans (W.vertex_root t).symm)
    simp [walks, h]
  | succ n ih =>
    intro a ha
    classical
    have hne : W.vertex t a ≠ (W.rule t).root := fun h => by
      have := (W.deg_eq t a).symm.trans (congrArg _ h)
      rw [(W.rule t).deg_root, ha] at this
      omega
    obtain ⟨b', hb, hdeg⟩ := (W.rule t).exists_lower hne
    obtain ⟨b, rfl⟩ := (W.vertex t).surjective b'
    rw [W.deg_eq, W.deg_eq, ha] at hdeg
    have hab : a ∈ W.nbr b := (mem_nbr t).1 ((W.rule t).mem_nbr_symm hb)
    have hpos := ih b (by omega)
    rw [walks_succ_apply]
    refine Nat.lt_of_lt_of_le (by rwa [if_pos hab]) (Finset.single_le_sum
      (f := fun c => if a ∈ W.nbr c then W.walks n c else 0) (fun c _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.2 hpos.ne'))

variable {W} {t : G} (R : W.Realisation.{z, w, v, u} t)

/-- The class of the unit object is the class of the root. -/
theorem Realisation.mk_L_root :
    (GrothendieckRing.mk (R.L W.root) : GrothendieckRing R.C) =
      GrothendieckRing.mk (𝟙_ R.C) := by
  have key : ∀ {a : (W.rule t).V} (h : (W.rule t).AtLevel 0 a), a = (W.rule t).root →
      Nonempty (R.corners.obj h ≅ 𝟙_ R.C) := by
    rintro _ h rfl
    exact ⟨R.corners.rootIso⟩
  have h0 : W.AtLevel 0 W.root := by
    rw [AtLevel, ← W.deg_eq t, W.vertex_root, (W.rule t).deg_root]
    exact ⟨le_rfl, rfl⟩
  obtain ⟨e⟩ := R.nonempty_iso_objAt h0
  obtain ⟨e'⟩ := key (h0.vertex t) (W.vertex_root t)
  exact GrothendieckRing.mk_eq_of_iso (e.symm ≪≫ e')

/-- The rule for the product with the generating object. -/
theorem Realisation.mk_L_mul_X (a : W.V) :
    (GrothendieckRing.mk (R.L a) * GrothendieckRing.mk R.X : GrothendieckRing R.C) =
      ∑ b ∈ W.nbr a, GrothendieckRing.mk (R.L b) := by
  have := IsLocallyFinite.hasFiniteBiproducts k R.C
  have ha : W.AtLevel (W.deg a) a := ⟨le_rfl, rfl⟩
  obtain ⟨s, r, hsr, horth, htot, -⟩ :=
    R.corners.exists_decomposition R.isPowerTower (ha.vertex t)
  rw [← GrothendieckRing.mk_tensor,
    GrothendieckRing.mk_eq_sum_of_orthogonal_total (fun b => R.corners.obj _) r s hsr horth htot]
  have hsucc : ∀ b ∈ W.nbr a, W.AtLevel (W.deg a + 1) b := fun b hb => by
    rw [AtLevel, ← W.deg_eq t b]
    exact (ha.vertex t).succ ((mem_nbr t).2 hb)
  symm
  refine Finset.sum_bij (fun b hb => ⟨W.vertex t b, (mem_nbr t).2 hb⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun b _ c _ h => (W.vertex t).injective (congrArg Subtype.val h)) (fun b _ => ?_)
    fun b hb => ?_
  · obtain ⟨c, hc⟩ := (W.vertex t).surjective b.1
    exact ⟨c, (mem_nbr t).1 (hc ▸ b.2), Subtype.ext hc⟩
  · obtain ⟨e⟩ := R.nonempty_iso_objAt (hsucc b hb)
    exact (GrothendieckRing.mk_eq_of_iso e).symm

/-- The classes of the powers of the generating object. -/
theorem Realisation.mk_lpow (n : ℕ) :
    (GrothendieckRing.mk (lpow R.X n) : GrothendieckRing R.C) =
      (W.walks n).sum fun a l => l • GrothendieckRing.mk (R.L a) := by
  induction n with
  | zero => rw [walks, Finsupp.sum_single_index (by simp), one_smul, R.mk_L_root]
  | succ n ih =>
    change GrothendieckRing.mk (lpow R.X n ⊗ R.X) = _
    rw [GrothendieckRing.mk_tensor, ih, walks, Finsupp.sum_mul,
      Finsupp.sum_sum_index (h := fun a l => l • GrothendieckRing.mk (R.L a))
        (fun a => zero_smul ℕ _) (fun a l l' => add_smul l l' _)]
    refine Finsupp.sum_congr fun a _ => ?_
    rw [smul_mul_assoc, R.mk_L_mul_X, Finset.smul_sum,
      ← Finsupp.sum_finsetSum_index (h := fun a l => l • GrothendieckRing.mk (R.L a))
        (fun a => zero_smul ℕ _) (fun a l l' => add_smul l l' _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact (Finsupp.sum_single_index
      (h := fun a l => l • (GrothendieckRing.mk (R.L a) : GrothendieckRing R.C))
      (zero_smul ℕ _)).symm

variable [IsAlgClosed k]

/-- The coefficient at a vertex, as an additive map on the Grothendieck ring. -/
theorem Realisation.exists_coeff (c : W.V) : ∃ φ : GrothendieckRing R.C →+ ℤ,
    (∀ a b, φ (GrothendieckRing.mk (R.L a ⊗ R.L b)) = (R.mult a b c : ℤ)) ∧
      φ (GrothendieckRing.mk (R.L c)) = 1 ∧
        ∀ a, a ≠ c → φ (GrothendieckRing.mk (R.L a)) = 0 := by
  obtain ⟨φ, hφ⟩ := GrothendieckRing.exists_addMonoidHom_finrank_hom k (R.L c)
  have := R.simple_L c
  refine ⟨φ, fun a b => hφ _, by rw [hφ, finrank_end_simple]; rfl, fun a ha => ?_⟩
  have := R.simple_L a
  rw [hφ, finrank_hom_simple_eq_zero k ⟨fun e => ha (R.eq_of_iso ⟨e⟩).symm⟩]
  rfl

/-- The walks are products of walks, weighted by the multiplicities. -/
theorem Realisation.sum_mult (m n : ℕ) (c : W.V) :
    ∑ p ∈ (W.walks m).support ×ˢ (W.walks n).support,
        W.walks m p.1 * W.walks n p.2 * R.mult p.1 p.2 c = W.walks (m + n) c := by
  obtain ⟨φ, hφ, hφc, hφne⟩ := R.exists_coeff c
  have h1 : φ (GrothendieckRing.mk (lpow R.X (m + n))) = (W.walks (m + n) c : ℤ) := by
    rw [R.mk_lpow, Finsupp.sum, map_sum, Finset.sum_eq_single c]
    · rw [map_nsmul, hφc, nsmul_one]
    · intro a _ hac
      rw [map_nsmul, hφne a hac, nsmul_zero]
    · intro hc
      rw [Finsupp.notMem_support_iff.1 hc, zero_smul, map_zero]
  rw [← GrothendieckRing.mk_eq_of_iso (lpowAdd R.X m n), GrothendieckRing.mk_tensor, R.mk_lpow,
    R.mk_lpow, Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum, ← Finset.sum_product', map_sum] at h1
  have h2 : ∀ p ∈ (W.walks m).support ×ˢ (W.walks n).support,
      φ ((W.walks m p.1 • GrothendieckRing.mk (R.L p.1)) *
        (W.walks n p.2 • GrothendieckRing.mk (R.L p.2))) =
        ((W.walks m p.1 * W.walks n p.2 * R.mult p.1 p.2 c : ℕ) : ℤ) := fun p _ => by
    rw [smul_mul_smul_comm, ← GrothendieckRing.mk_tensor, map_nsmul, hφ, nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl h2, ← Nat.cast_sum] at h1
  exact_mod_cast h1

variable [IsTopologicalRing k] [ContinuousInv₀ k] [T1Space k]

/-- Near a point every realisation has the multiplicities of a given one at the point. -/
theorem Realisation.eventually_mult_eq (a b c : W.V) :
    ∀ᶠ s in 𝓝 t, ∀ S : W.Realisation.{z, w, v', u'} s, S.mult a b c = R.mult a b c := by
  have hab : (a, b) ∈ (W.walks (W.deg a)).support ×ˢ (W.walks (W.deg b)).support :=
    Finset.mem_product.2 ⟨Finsupp.mem_support_iff.2 (W.walks_deg_pos t a).ne',
      Finsupp.mem_support_iff.2 (W.walks_deg_pos t b).ne'⟩
  have h := (Filter.eventually_all_finset
    ((W.walks (W.deg a)).support ×ˢ (W.walks (W.deg b)).support)).2
    fun p _ => R.eventually_mult_le.{z, w, v, u, v', u'} p.1 p.2 c
  filter_upwards [h] with s hs S
  have hle := fun p hp => Nat.mul_le_mul_left
    (W.walks (W.deg a) p.1 * W.walks (W.deg b) p.2) (hs p hp S)
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1
    ((R.sum_mult _ _ c).trans (S.sum_mult _ _ c).symm) _ hab
  exact (Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (W.walks_deg_pos t a) (W.walks_deg_pos t b)) heq).symm

/-- On a connected space of parameters with a realisation at every point, the multiplicities are
those of any realisation at any point. -/
theorem Realisation.mult_eq [PreconnectedSpace G] (S : ∀ s, W.Realisation.{z, w, v', u'} s)
    (s : G) (a b c : W.V) : (S s).mult a b c = R.mult a b c := by
  have hloc : IsLocallyConstant fun s => (S s).mult a b c :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s => by
      filter_upwards [(S s).eventually_mult_eq.{z, w, v', u', v', u'} a b c] with s' hs'
      exact hs' (S s')
  exact (hloc.apply_eq_of_preconnectedSpace s t).trans
    ((R.eventually_mult_eq.{z, w, v, u, v', u'} a b c).self_of_nhds (S t))

end TubaWenzl.WalkFamily
