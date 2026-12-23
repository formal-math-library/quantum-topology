/-
The blobs of a compact piecewise-linear manifold and its fields.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.Cuts
import Canon.Lemmas.StatementNotions.PLBlobs.Cuts
import Canon.Lemmas.StatementNotions.PLBlobs.Parts

/-!
# Blobs and fields of a manifold

The fields of a compact piecewise-linear manifold, its blobs and a local relation satisfy the laws
of `Cuts`.  The part of a field outside a blob is the class of all fields that agree with it outside
the blob.

## Main definitions

* `FurtherProofs.BlobGluing.blobCuts U ν`: the fields on `X` and the blobs of `X`, with names `ν`.
-/

open Set PLBlob PLTopology Function

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

open scoped Classical in
/-- The terms with the same outer part are a sum over the values of a finer outer part. -/
theorem innerPart_mem_of_finer {K F α ρ σ : Type*} [Field K] {i : F → α} {o : F → ρ} {o' : F → σ}
    {r : σ} {u : F →₀ K} {N : Submodule K (α →₀ K)}
    (ho : ∀ x ∈ u.support, ∀ y ∈ u.support, o x = o y → o' x = o' y)
    (h : ∀ x ∈ u.support, o' x = r → innerPart i o (o x) u ∈ N) : innerPart i o' r u ∈ N := by
  rw [Cuts.innerPart_eq_sum, ← Finset.sum_fiberwise_of_maps_to (g := o)
    fun x hx => Finset.mem_image_of_mem _ hx]
  refine Submodule.sum_mem _ fun c hc => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨hx, hxr⟩ := Finset.mem_filter.1 hx
  convert h x hx hxr using 1
  rw [Cuts.innerPart_eq_sum, Finset.filter_filter]
  exact Finset.sum_congr (Finset.filter_congr fun y hy =>
    ⟨fun h => h.2, fun h => ⟨(ho y hy x hx h).trans hxr, h⟩⟩) fun _ _ => rfl

theorem mapDomain_innerPart {K F α α' ρ : Type*} [Field K] {i : F → α} {i' : F → α'} {o : F → ρ}
    {r : ρ} {u : F →₀ K} {g : α → α'} (h : ∀ x ∈ u.support, o x = r → g (i x) = i' x) :
    (innerPart i o r u).mapDomain g = innerPart i' o r u := by
  classical
  rw [Cuts.innerPart_eq_sum, Cuts.innerPart_eq_sum, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finsupp.mapDomain_single, h z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2]

section Outside

variable {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)} {a b : Blob X}
  {Q : Finset (Blob X)} {x x' y y' : S.Field X}

/-- The part of a field outside a blob: the class of the fields that agree outside the blob. -/
def outsidePart (b : Blob X) (x : S.Field X) : Quot (S.SameOutside b.map) := Quot.mk _ x

theorem minimal_singleton (b : Blob X) : Minimal (· ∈ ({b} : Finset (Blob X))) b :=
  ⟨Finset.mem_singleton_self b, fun _ hc _ => (Finset.mem_singleton.1 hc).ge⟩

theorem replace_restrict_eq (hx' : S.IsCut Q x') (ha : a ∈ Q) (h : S.SameOutside a.map x x') :
    S.replace a (S.restrict a x') x = x' :=
  SystemOfFields.replace_eq h (hx'.restricts ha)

/-- Fields that agree outside a blob. -/
theorem outside_eq_iff (hx : S.IsCut Q x) (hb : b ∈ Q) :
    outsidePart b x = outsidePart b x' ↔ S.SameOutside b.map x x' := by
  refine ⟨fun h => ?_, Quot.sound⟩
  have h' (y y') (h : S.SameOutside b.map y y') :
      S.SameOutside b.map x y = S.SameOutside b.map x y' :=
    propext ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩
  have hb' := hx.mono (Finset.singleton_subset_iff.2 hb)
  refine (congrArg (Quot.lift (S.SameOutside b.map x) h') h).mp ?_
  exact (hb'.sameOutside_replace (minimal_singleton b) _).trans
    (hb'.sameOutside_replace (minimal_singleton b) (S.restrict b x)).symm

theorem restrict_eq_of_le (hx : S.IsCut Q x) (hy : S.IsCut Q y) (ha : a ∈ Q) (hb : b ∈ Q)
    (hab : a ≤ b) (h : S.restrict b x = S.restrict b y) : S.restrict a x = S.restrict a y := by
  obtain ⟨t, ht, hta⟩ := hab
  have h1 := S.restricts_of_comp ht.isPL (hx.restricts hb) (hta ▸ hx.restricts ha)
  exact S.restricts_unique h1
    (h ▸ S.restricts_of_comp ht.isPL (hy.restricts hb) (hta ▸ hy.restricts ha))

theorem restrict_eq_of_not_le (hx : S.IsCut Q x) (hx' : S.IsCut Q x') (ha : Minimal (· ∈ Q) a)
    (hb : b ∈ Q) (hab : ¬a ≤ b) (h : S.SameOutside a.map x x') :
    S.restrict b x = S.restrict b x' := by
  rw [← replace_restrict_eq hx' ha.1 h, hx.restrict_replace ha hb hab]

theorem bd_restrict_eq (hx : S.IsCut Q x) (hx' : S.IsCut Q x') (ha : a ∈ Q)
    (h : S.SameOutside a.map x x') : S.bd (S.restrict a x) = S.bd (S.restrict a x') :=
  h.bd_eq_restrict (hx.restricts ha) (hx'.restricts ha)

open Classical in
theorem minimal_pair (h : a ≤ b) : Minimal (· ∈ ({a, b} : Finset (Blob X))) a := by
  refine ⟨by simp, fun c hc _ => ?_⟩
  rcases Finset.mem_insert.1 hc with rfl | hc
  exacts [le_rfl, Finset.mem_singleton.1 hc ▸ h]

/-- Fields that agree outside a blob agree outside every larger blob, and on the larger blob they
agree outside the smaller one. -/
theorem sameOutside_of_isPart (hx : S.IsCut Q x) (ha : a ∈ Q) (hb : b ∈ Q) {t : a.ball → b.ball}
    (ht : IsPart t) (hta : b.map ∘ t = a.map) (h : S.SameOutside a.map x x') :
    S.SameOutside b.map x x' ∧
      ∀ {d d'}, S.Restricts b.map x d → S.Restricts b.map x' d' → S.SameOutside t d d' := by
  classical
  have := a.exists_notMem_rim.nonempty
  have hQ : {a, b} ⊆ Q := Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)
  obtain ⟨R, M, i, j, s, m, hij, hi, hm, hQ⟩ :=
    (hx.mono hQ).exists_summand (minimal_pair ⟨t, ht, hta⟩)
  exact (hta ▸ h).of_comp ht hij (hi.trans hta.symm) (hQ b (by simp)) hm

theorem sameOutside_of_le (hx : S.IsCut Q x) (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≤ b)
    (h : S.SameOutside a.map x x') : S.SameOutside b.map x x' :=
  let ⟨_, ht, hta⟩ := hab
  (sameOutside_of_isPart hx ha hb ht hta h).1

/-- Fields that agree outside a blob of a part agree outside the part, and on the part they agree
outside the blob. -/
theorem sameOutside_of_part {D : Manifold (k + 1)} {p : D → X} {b : Blob D} {d : S.Field D}
    (hd : S.IsCut {b} d) (hx : S.SameOutside p x x) (hxd : S.Restricts p x d)
    (h : S.SameOutside (p ∘ b.map) x x') : S.SameOutside p x x' ∧
      ∀ {d d'}, S.Restricts p x d → S.Restricts p x' d' → S.SameOutside b.map d d' := by
  obtain ⟨R, M, u, v, s, m, -, huv, rfl, hm, -⟩ := hx
  obtain ⟨R₁, M₁, i, j, t, m₁, hij, hi, hm₁, -⟩ := hd.exists_summand (minimal_singleton b)
  obtain ⟨M₂, u', v', s', huv', hsu, -, -, hs, hS⟩ := exists_refinement t huv s
  obtain ⟨m₂, hm₂, -⟩ := hS S hm (S.restricts_of_comp huv.isPL_left hm.restricts_proj hxd) hm₁
  obtain ⟨R₂, r, hr⟩ := huv'.exists_comp hij
  have := b.exists_notMem_rim.nonempty
  exact h.of_comp b.isPart_map hr (hi ▸ funext fun y => hsu (i y)) (hs _ (.first huv rfl)) hm₂

/-- Agreeing outside a smaller blob depends only on the restrictions to the larger one. -/
theorem sameOutside_of_restrict_eq (hx : S.IsCut Q x) (hx' : S.IsCut Q x') (hy : S.IsCut Q y)
    (hy' : S.IsCut Q y') (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≤ b)
    (h : S.restrict b x = S.restrict b y) (h' : S.restrict b x' = S.restrict b y')
    (hxx' : S.SameOutside a.map x x') (hyy' : S.SameOutside b.map y y') :
    S.SameOutside a.map y y' := by
  obtain ⟨t, ht, hta⟩ := hab
  have := (sameOutside_of_isPart hx ha hb ht hta hxx').2 (hx.restricts hb) (hx'.restricts hb)
  rw [h, h'] at this
  exact hta ▸ hyy'.comp (hy.restricts hb) (hy'.restricts hb) this

/-- Fields that agree outside `a` do so after the same change on another blob. -/
theorem sameOutside_of_disjoint (hx : S.IsCut Q x) (hx' : S.IsCut Q x') (hy : S.IsCut Q y)
    (hy' : S.IsCut Q y') (ha : Minimal (· ∈ Q) a) (hb : Minimal (· ∈ Q) b) (hab : a ≠ b)
    (h : S.SameOutside b.map x y) (h' : S.SameOutside b.map x' y')
    (hyy' : S.restrict b y = S.restrict b y') (hxx' : S.SameOutside a.map x x') :
    S.SameOutside a.map y y' := by
  rw [← replace_restrict_eq hy hb.1 h, ← replace_restrict_eq hy' hb.1 h', hyy',
    ← replace_restrict_eq hx' ha.1 hxx', hx.replace_comm hb ha hab.symm]
  exact (hx.replace hb _).sameOutside_replace ha _

end Outside

section Names

variable {k : ℕ} {X : Manifold (k + 1)} {γ : Type*} {ν : γ ≃ Blob X} {Q : Finset γ} {a b : γ}

theorem mem_map_names (h : b ∈ Q) : ν b ∈ Q.map ν.toEmbedding :=
  (Finset.mem_map' ν.toEmbedding).2 h

theorem minimal_map_names (h : b ∈ Q) (hQ : ∀ c ∈ Q, ¬ν c < ν b) :
    Minimal (· ∈ Q.map ν.toEmbedding) (ν b) := by
  refine minimal_iff_forall_lt.2 ⟨mem_map_names h, fun c hcb hc => ?_⟩
  obtain ⟨c, hc', rfl⟩ := Finset.mem_map.1 hc
  exact hQ c hc' hcb

/-- In a pair of blobs the blob `a` is minimal if `b` does not lie inside it. -/
theorem minimal_map_pair [DecidableEq γ] (hba : ¬ν b < ν a) :
    Minimal (· ∈ ({a, b} : Finset γ).map ν.toEmbedding) (ν a) :=
  minimal_map_names (Finset.mem_insert_self a {b}) fun c hc h => by
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact lt_irrefl _ h
    · exact hba (Finset.mem_singleton.1 hc ▸ h)

end Names

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] (U : LocalRelations S K)
  {X : Manifold (n + 1)} {γ : Type*} [DecidableEq γ] (ν : γ ≃ Blob X)

/-- The blobs of `X`, with names in `γ`, and the fields on `X`. -/
def blobCuts : Cuts K γ (S.Field X) where
  inside b b' := ν b < ν b'
  order :=
    { irrefl := fun b => lt_irrefl (ν b)
      trans := fun _ _ _ h h' => h.trans h' }
  Part b := S.Field (ν b).ball
  Out b := Quot (S.SameOutside (ν b).map)
  Bd b := S.Field (ν b).ball.boundary
  IsCut Q := S.IsCut (Q.map ν.toEmbedding)
  res b := S.restrict (ν b)
  out b := outsidePart (ν b)
  bd b := S.bd
  rel b := U.rel _ (ν b).isBall_ball
  isCut_mono h hx := hx.mono (Finset.map_subset_map.2 h)
  eq_of_parts {T x x'} hx hx' h h' := by
    have hT := Finset.mem_singleton_self T
    have hT' : ν T ∈ ({T} : Finset γ).map ν.toEmbedding := mem_map_names hT
    rw [← replace_restrict_eq hx' hT' ((outside_eq_iff hx hT').1 h'), ← h,
      hx.replace_restrict_self (minimal_map_names hT fun c hc => ?_)]
    exact Finset.mem_singleton.1 hc ▸ lt_irrefl _
  bd_eq {T x x'} hx hx' h :=
    have hT : ν T ∈ ({T} : Finset γ).map ν.toEmbedding := mem_map_names (by simp)
    bd_restrict_eq hx hx' hT ((outside_eq_iff hx hT).1 h)
  exists_exchange {Q x T a} hx hT hmin ha := by
    have hT' := minimal_map_names hT hmin
    exact ⟨S.replace _ a x, hx.replace hT' a, hx.restrict_replace_self hT' ha.symm,
      Quot.sound (hx.sameOutside_replace hT' a).symm⟩
  isCut_union {Q P x x' T} hx hT hmin hP hx' h := by
    refine hx.union hx' (mem_map_names hT) (mem_map_names (Finset.mem_insert_self T P)) h.symm
      (fun b hb => ?_) (fun b hb h => ?_) fun b hb => ?_
    · obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hb
      rcases Finset.mem_insert.1 hb' with rfl | hb'
      exacts [le_rfl, (hP b hb').le]
    · obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hb
      exact absurd h (hmin b hb')
    · obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hb
      exact (Finset.mem_union.1 hb').imp mem_map_names
        fun h => mem_map_names (Finset.mem_insert_of_mem h)
  res_of_inside {q T x y} hqT hx hy h := restrict_eq_of_le hx hy (minimal_map_pair hqT.not_gt).1
    (mem_map_names (by simp)) hqT.le h
  out_of_inside {q T x x'} hqT hx hx' h := by
    have hq := minimal_map_pair hqT.not_gt
    have hT : ν T ∈ ({q, T} : Finset γ).map ν.toEmbedding := mem_map_names (by simp)
    exact Quot.sound (sameOutside_of_le hx hq.1 hT hqT.le ((outside_eq_iff hx hq.1).1 h))
  out_of_res {q T x x' y y'} hqT hx hx' hy hy' h h' hxx' hyy' := by
    have hq := minimal_map_pair hqT.not_gt
    have hT : ν T ∈ ({q, T} : Finset γ).map ν.toEmbedding := mem_map_names (by simp)
    exact Quot.sound (sameOutside_of_restrict_eq hx hx' hy hy' hq.1 hT hqT.le h h'
      ((outside_eq_iff hx hq.1).1 hxx') ((outside_eq_iff hy hT).1 hyy'))
  res_of_disjoint {q T x x'} hqT hTq hne hx hx' h := by
    have hq := minimal_map_pair hTq
    exact restrict_eq_of_not_le hx hx' hq (mem_map_names (by simp))
      (fun h => h.eq_or_lt.elim (fun h => hne (ν.injective h)) hqT)
      ((outside_eq_iff hx hq.1).1 h)
  out_of_disjoint {q T x x' y y'} hqT hTq hne hx hx' hy hy' h h' hyy' hxx' := by
    have hq := minimal_map_pair hTq
    have hT := Finset.pair_comm T q ▸ minimal_map_pair hqT
    exact Quot.sound (sameOutside_of_disjoint hx hx' hy hy' hq hT (fun h => hne (ν.injective h))
      ((outside_eq_iff hx hT.1).1 h) ((outside_eq_iff hx' hT.1).1 h') hyy'
      ((outside_eq_iff hx hq.1).1 hxx'))
  ideal {q T u} hqT hu h x hx := by
    have hq := minimal_map_pair hqT.not_gt
    have hT : ν T ∈ ({q, T} : Finset γ).map ν.toEmbedding := mem_map_names (by simp)
    refine innerPart_mem_of_finer (o := outsidePart (ν q))
      (fun y hy z hz hyz => ?_) fun y hy hyx => ?_
    · exact Quot.sound (sameOutside_of_le (hu y hy) hq.1 hT hqT.le
        ((outside_eq_iff (hu y hy) hq.1).1 hyz))
    have key := U.mapDomain_mem_relOn (hu y hy) hq hT hqT.le (h y hy)
    rwa [LocalRelations.relOn, bd_restrict_eq (hu y hy) (hu x hx) hT
      ((outside_eq_iff (hu y hy) hT).1 hyx), mapDomain_innerPart fun z hz hzy => by
        rw [replace_restrict_eq (hu z hz) hq.1
          ((outside_eq_iff (hu y hy) hq.1).1 hzy.symm)]] at key

end FurtherProofs.BlobGluing

end
