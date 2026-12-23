/-
Convergence of maps to a symmetric product from where their points accumulate.
-/
import Canon.Lemmas.SymmetricProduct.Orderings
import Canon.Lemmas.SymmetricProduct.Count
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Limits of maps to a symmetric product

Maps of a locally connected space to a symmetric product converge uniformly on compact sets to a
map as soon as near every point their points lie near those of the limit and on a dense set they
converge: on a connected neighbourhood the number of points near each point of the limit is
constant, so it is that of the limit.

## Main results

* `SymmetricProductSpace.isClosed_setOf_forall_mem`: tuples in a closed set.
* `SymmetricProductSpace.countP_eq_of_nodup`: a tuple with a point near each of distinct points.
* `SymmetricProductSpace.mem_of_countP_eq`: counts near the points determine a neighbourhood.
* `SymmetricProductSpace.tendsto_of_points_mem`: the criterion.
-/

open Filter Set Topology

namespace SymmetricProductSpace

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The tuples all of whose points lie in a closed set form a closed set. -/
theorem isClosed_setOf_forall_mem {C : Set S} (hC : IsClosed C) :
    IsClosed {M : SymmetricProductSpace S d | ∀ a ∈ points M, a ∈ C} := by
  rw [← isQuotientMap_mk.isClosed_preimage,
    show (mk : (Fin d → S) → SymmetricProductSpace S d) ⁻¹' {M | ∀ a ∈ points M, a ∈ C} =
      univ.pi fun _ => C by
        ext q
        simp [mem_points_mk]]
  exact isClosed_set_pi fun _ _ => hC

/-- A tuple with a point near each of as many distinct points has just one there. -/
theorem countP_eq_of_nodup {M M₀ : SymmetricProductSpace S d} (hnd : (points M₀).Nodup)
    {W : S → Set S}
    (hd : ∀ a ∈ points M₀, ∀ b ∈ points M₀, a ≠ b → Disjoint (W a) (W b))
    (hex : ∀ a ∈ points M₀, ∃ x ∈ points M, x ∈ W a) (hself : ∀ a ∈ points M₀, a ∈ W a)
    {a : S} (ha : a ∈ points M₀) [DecidablePred (· ∈ W a)] :
    (points M).countP (· ∈ W a) = (points M₀).countP (· ∈ W a) := by
  classical
  obtain ⟨q, rfl⟩ := mk_surjective M₀
  obtain ⟨r, rfl⟩ := mk_surjective M
  have hq : Function.Injective q := nodup_points_mk.1 hnd
  have hmem : ∀ j, q j ∈ points (mk q) := fun j => mem_points_mk.2 ⟨j, rfl⟩
  have hex' : ∀ j, ∃ k, r k ∈ W (q j) := fun j => by
    obtain ⟨x, hx, hxW⟩ := hex _ (hmem j)
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
    exact ⟨k, hxW⟩
  choose σ hσ using hex'
  have hinj : Function.Injective σ := fun i j h => hq (by_contra fun hne =>
    disjoint_left.1 (hd _ (hmem i) _ (hmem j) hne) (hσ i) (h ▸ hσ j))
  obtain ⟨j, rfl⟩ := mem_points_mk.1 ha
  have hiff : ∀ k, r k ∈ W (q j) ↔ k = σ j := fun k => by
    obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.1 hinj) k
    refine ⟨fun h => congrArg σ (hq (by_contra fun hne => ?_)), fun h => h ▸ hσ j⟩
    exact disjoint_left.1 (hd _ (hmem i) _ (hmem j) hne) (hσ i) h
  have hiff' : ∀ i, q i ∈ W (q j) ↔ i = j := fun i => by
    refine ⟨fun h => hq (by_contra fun hne => ?_), fun h => h ▸ hself _ (hmem _)⟩
    exact disjoint_left.1 (hd _ (hmem i) _ (hmem j) hne) (hself _ (hmem i)) h
  simp only [points_mk, ← Fin.univ_val_map, Multiset.countP_map]
  rw [Multiset.filter_congr fun k _ => hiff k, Multiset.filter_congr fun i _ => hiff' i]
  simp [Multiset.filter_eq', Multiset.count_eq_one_of_mem Finset.univ.nodup]

/-- Near each tuple a set contains all tuples with as many points as it has near each of its
points and none elsewhere. -/
theorem mem_of_countP_eq [T2Space S] {M₀ : SymmetricProductSpace S d}
    {U : Set (SymmetricProductSpace S d)} (hU : U ∈ 𝓝 M₀) :
    ∃ W : S → Set S, (∀ a ∈ points M₀, IsOpen (W a) ∧ a ∈ W a) ∧
      (∀ a ∈ points M₀, ∀ b ∈ points M₀, a ≠ b → Disjoint (W a) (W b)) ∧
      ∀ M : SymmetricProductSpace S d,
        (∀ x ∈ points M, ∃ a ∈ points M₀, x ∈ W a) →
        (∀ a ∈ points M₀, ∀ [DecidablePred (· ∈ W a)],
          (points M).countP (· ∈ W a) = (points M₀).countP (· ∈ W a)) → M ∈ U := by
  classical
  obtain ⟨q, rfl⟩ := mk_surjective M₀
  obtain ⟨V, hV, hdisj⟩ := (finite_range q).t2_separation
  rw [← isOpenQuotientMap_mk.isOpenMap.map_nhds_eq mk.continuous.continuousAt, mem_map,
    nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, hsub⟩ := hU
  have hmem : ∀ {x : S}, x ∈ points (mk q) ↔ x ∈ range q := mem_points_mk
  set W : S → Set S := fun a => V a ∩ ⋂ k ∈ {k | q k = a}, interior (t k)
  have hW : ∀ a ∈ points (mk q), IsOpen (W a) ∧ a ∈ W a := fun a _ => by
    refine ⟨(hV a).2.inter ((toFinite _).isOpen_biInter fun k _ => isOpen_interior),
      (hV a).1, mem_iInter₂.2 fun k hk => ?_⟩
    exact mem_interior_iff_mem_nhds.2 ((show q k = a from hk) ▸ ht k)
  have hWd : ∀ a ∈ points (mk q), ∀ b ∈ points (mk q), a ≠ b → Disjoint (W a) (W b) :=
    fun a ha b hb hab =>
      (hdisj (hmem.1 ha) (hmem.1 hb) hab).mono inter_subset_left inter_subset_left
  refine ⟨W, hW, hWd, fun M hM hcount => ?_⟩
  obtain ⟨r, rfl⟩ := mk_surjective M
  choose φ hφ hφW using fun k => hM (r k) (mem_points_mk.2 ⟨k, rfl⟩)
  have hiff : ∀ a ∈ points (mk q), ∀ k, r k ∈ W a ↔ φ k = a := fun a ha k => by
    refine ⟨fun h => by_contra fun hne => ?_, fun h => h ▸ hφW k⟩
    exact disjoint_left.1 (hWd _ (hφ k) a ha hne) (hφW k) h
  have hiff' : ∀ a ∈ points (mk q), ∀ k, q k ∈ W a ↔ q k = a := fun a ha k => by
    refine ⟨fun h => by_contra fun hne => ?_, fun h => h.symm ▸ (hW a ha).2⟩
    exact disjoint_left.1 (hWd _ (mem_points_mk.2 ⟨k, rfl⟩) a ha hne)
      (hW _ (mem_points_mk.2 ⟨k, rfl⟩)).2 h
  have hcard : ∀ a, Fintype.card {k // q k = a} = Fintype.card {k // φ k = a} := fun a => by
    by_cases ha : a ∈ points (mk q)
    · have h := hcount a ha
      simp only [points_mk, ← Fin.univ_val_map, Multiset.countP_map] at h
      rw [Multiset.filter_congr fun k _ => hiff a ha k,
        Multiset.filter_congr fun k _ => hiff' a ha k] at h
      simpa [Fintype.card_subtype, Finset.card_def] using h.symm
    · rw [Fintype.card_eq_zero_iff.2
          ⟨fun k : {k // q k = a} => ha (k.2 ▸ mem_points_mk.2 ⟨k.1, rfl⟩)⟩,
        Fintype.card_eq_zero_iff.2 ⟨fun k : {k // φ k = a} => ha (k.2 ▸ hφ k.1)⟩]
  set σ : Fin d ≃ Fin d := Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (hcard a)
  have hσ : ∀ k, φ (σ k) = q k := fun k => Equiv.ofFiberEquiv_map _ k
  rw [show (mk r : SymmetricProductSpace S d) = mk (r ∘ σ) from (mk_eq_mk_iff _ _).2 ⟨σ, rfl⟩]
  refine hsub fun k _ => interior_subset ?_
  exact mem_iInter₂.1 (hφW (σ k)).2 k (hσ k).symm

/-- **The criterion.** -/
theorem tendsto_of_points_mem [T2Space S] {D : Type*} [TopologicalSpace D]
    [LocallyConnectedSpace D] {ι : Type*} {l : Filter ι}
    {w : ι → C(D, SymmetricProductSpace S d)} {w₀ : C(D, SymmetricProductSpace S d)} {A : Set D}
    (hA : Dense A) (hpt : ∀ z ∈ A, Tendsto (fun i => w i z) l (𝓝 (w₀ z)))
    (hsub : ∀ p, ∀ O : Set S, IsOpen O → (∀ a ∈ points (w₀ p), a ∈ O) →
      ∀ᶠ b in l ×ˢ 𝓝 p, ∀ a ∈ points (w b.1 b.2), a ∈ O) :
    Tendsto w l (𝓝 w₀) := by
  classical
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U hU hmaps
  suffices h : ∀ p ∈ K, ∀ᶠ b in l ×ˢ 𝓝 p, w b.1 b.2 ∈ U by
    have h' : ∀ᶠ b in l ×ˢ 𝓝ˢ K, w b.1 b.2 ∈ U := hK.mem_prod_nhdsSet_of_forall h
    obtain ⟨P, hP, Q, hQ, hsub'⟩ := eventually_prod_iff.1 h'
    exact hP.mono fun i hi x hx => hsub' hi (subset_of_mem_nhdsSet hQ hx)
  intro p hp
  obtain ⟨W, hW, hWd, hWU⟩ := mem_of_countP_eq (hU.mem_nhds (hmaps hp))
  set O : Set S := ⋃ a ∈ {a | a ∈ points (w₀ p)}, W a
  have hO : IsOpen O := isOpen_biUnion fun a ha => (hW a ha).1
  have hpO : ∀ a ∈ points (w₀ p), a ∈ O := fun a ha =>
    mem_biUnion (show a ∈ {a | a ∈ points (w₀ p)} from ha) (hW a ha).2
  -- around each value the counts are locally constant
  have hloc : ∀ (M : SymmetricProductSpace S d), (∀ x ∈ points M, x ∈ O) → ∀ a ∈ points (w₀ p),
      ∀ᶠ M' in 𝓝 M, (points M').countP (· ∈ W a) = (points M).countP (· ∈ W a) := by
    intro M hM a ha
    refine eventually_countP_eq (hW a ha).1
      (isOpen_biUnion (s := {b | b ∈ points (w₀ p) ∧ b ≠ a}) fun b hb => (hW b hb.1).1)
      (disjoint_iUnion₂_right.2 fun b hb => hWd a ha b hb.1 hb.2.symm) fun x hx => ?_
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hM x hx)
    rcases eq_or_ne b a with rfl | hne
    · exact .inl hxb
    · exact .inr (mem_biUnion (show b ∈ {b | b ∈ points (w₀ p) ∧ b ≠ a} from ⟨hb, hne⟩) hxb)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (hsub p O hO hpO)
  have hQ0 : ∀ᶠ z in 𝓝 p, Q z ∧ ∀ a ∈ points (w₀ z), a ∈ O :=
    hQ.and (w₀.continuous.continuousAt.eventually
      ((isOpen_setOf_forall_mem hO).eventually_mem hpO))
  obtain ⟨Z, hZQ, hZo, hpZ, hZc⟩ :=
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance) p _ hQ0
  obtain ⟨z₀, hz₀A, hz₀⟩ := hA.inter_open_nonempty Z hZo ⟨p, hpZ⟩ |>.imp fun z hz => And.symm hz
  -- the counts are constant on the connected neighbourhood
  have hconst : ∀ (v : C(D, SymmetricProductSpace S d)), (∀ z ∈ Z, ∀ a ∈ points (v z), a ∈ O) →
      ∀ a ∈ points (w₀ p), ∀ z ∈ Z,
        (points (v z)).countP (· ∈ W a) = (points (v z₀)).countP (· ∈ W a) := by
    intro v hv a ha z hz
    have : PreconnectedSpace Z := isPreconnected_iff_preconnectedSpace.1 hZc.isPreconnected
    have hc : IsLocallyConstant fun y : Z => (points (v y)).countP (· ∈ W a) :=
      IsLocallyConstant.iff_eventually_eq _ |>.2 fun y =>
        ((v.continuous.comp continuous_subtype_val).continuousAt (x := y)).eventually
          (hloc _ (hv y y.2) a ha)
    exact hc.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨z₀, hz₀⟩
  have hev : ∀ᶠ i in l, P i ∧ ∀ a ∈ points (w₀ p),
      (points (w i z₀)).countP (· ∈ W a) = (points (w₀ z₀)).countP (· ∈ W a) :=
    hP.and (((points (w₀ p)).toFinset.eventually_all (l := l)
      (p := fun a i => (points (w i z₀)).countP (· ∈ W a) = (points (w₀ z₀)).countP (· ∈ W a))).2
        (fun a ha => (hpt z₀ hz₀A).eventually
          (hloc _ (hZQ hz₀).2 a (Multiset.mem_toFinset.1 ha))) |>.mono fun i h a ha =>
            h a (Multiset.mem_toFinset.2 ha))
  filter_upwards [hev.prod_mk (eventually_mem_set.2 (hZo.mem_nhds hpZ))] with ⟨i, z⟩ hb
  have hi : ∀ y ∈ Z, ∀ a ∈ points (w i y), a ∈ O := fun y hy => hPQ hb.1.1 (hZQ hy).1
  refine hWU _ (fun x hx => ?_) fun a ha => ?_
  · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hi z hb.2 x hx)
    exact ⟨a, ha, hxa⟩
  · intro _
    have h0 : ∀ y ∈ Z, ∀ a ∈ points (w₀ y), a ∈ O := fun y hy => (hZQ hy).2
    convert (hconst (w i) hi a ha z hb.2).trans
      ((hb.1.2 a ha).trans (hconst w₀ h0 a ha p hpZ).symm) using 2

end SymmetricProductSpace
