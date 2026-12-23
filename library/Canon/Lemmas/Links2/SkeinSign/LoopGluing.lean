/-
Gluing of characters of fundamental groups.
-/
import Canon.Lemmas.Covering.TransportConj
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.FurtherNotions.SpinSurface.LoopCharacter
import Canon.Lemmas.Skein.LinkingSign.ClassTransport

/-!
# Gluing of characters of fundamental groups

A character of the fundamental group has a value on every free loop. Characters on two open parts of
a space that agree on the loops in the intersection, which need not be connected, come from a
character of the space; and so do characters on a directed family of open parts.

## Main statements

* `Published2.SkeinSign.exists_isLoopPullback_union`: two open parts.
* `Published2.SkeinSign.exists_isLoopPullback_directed`: a directed family of open parts.
-/

open Set Topology FundamentalGroup
open FurtherNotions.SpinSurface (IsLoopPullback)

noncomputable section

namespace Published2.SkeinSign

universe u

variable {X P Q : Type u} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Q]
  [PathConnectedSpace P] [PathConnectedSpace Q] {A : Type*} [CommGroup A]

/-- **Gluing of characters.** A space is the union of the images of two open embeddings of
path-connected spaces. Two characters with the same value on the loops in both images are the
restrictions of one character of the space. -/
theorem exists_isLoopPullback_union {i : C(P, X)} {j : C(Q, X)} (hi : IsOpenEmbedding i)
    (hj : IsOpenEmbedding j) (hij : range i ∪ range j = univ) {p₀ : P} {q₀ : Q}
    {f : FundamentalGroup P p₀ →* A} {g : FundamentalGroup Q q₀ →* A}
    (hfg : ∀ (γ : C(Circle, P)) (δ : C(Circle, Q)), i.comp γ = j.comp δ → ∀ a b,
      RepresentsLoop a γ → RepresentsLoop b δ → f a = g b) (x₀ : X) :
    ∃ h : FundamentalGroup X x₀ →* A, IsLoopPullback i f h ∧ IsLoopPullback j g h := by
  classical
  obtain ⟨τ, rfl⟩ := PathTransport.exists_holonomyHom_eq p₀ f
  obtain ⟨τ', rfl⟩ := PathTransport.exists_holonomyHom_eq q₀ g
  let eP : P ≃ₜ range i := hi.isEmbedding.toHomeomorph
  let eQ : Q ≃ₜ range j := hj.isEmbedding.toHomeomorph
  have hP : ∀ y : range i, i (eP.symm y) = y := fun y =>
    congrArg Subtype.val (eP.apply_symm_apply y)
  have hQ : ∀ y : range j, j (eQ.symm y) = y := fun y =>
    congrArg Subtype.val (eQ.apply_symm_apply y)
  let c : C((range i ∩ range j : Set X), range i) := ContinuousMap.inclusion inter_subset_left
  let c' : C((range i ∩ range j : Set X), range j) := ContinuousMap.inclusion inter_subset_right
  let σ := τ.comap (eP.symm : C(range i, P))
  let σ' := τ'.comap (eQ.symm : C(range j, Q))
  -- the transports agree on the loops in the intersection, so they differ there by a gauge
  obtain ⟨φ, hφ⟩ := PathTransport.exists_gauge_eq_of_conj (σ'.comap c') (σ.comap c) fun x =>
    ⟨x, .refl x, 1, fun p => by
      rw [inv_one, one_mul, mul_one]
      obtain ⟨ℓ, hℓ⟩ := exists_circleMap p
      let γ : C(Circle, P) := (eP.symm : C(range i, P)).comp (c.comp ℓ)
      let δ : C(Circle, Q) := (eQ.symm : C(range j, Q)).comp (c'.comp ℓ)
      obtain ⟨a, ha⟩ := exists_representsLoop p₀ γ
      obtain ⟨b, hb⟩ := exists_representsLoop q₀ δ
      have h1 := hfg γ δ (ContinuousMap.ext fun z => (hP (c (ℓ z))).trans (hQ (c' (ℓ z))).symm)
        a b ha hb
      rw [τ.holonomyHom_of_representsLoop ha, τ'.holonomyHom_of_representsLoop hb, inv_inj] at h1
      refine Eq.trans ?_ (h1.symm.trans ?_)
      · exact τ'.toFun_congr _ _ fun t => congrArg (fun y => eQ.symm (c' y)) (hℓ t).symm
      · exact τ.toFun_congr _ _ fun t => congrArg (fun y => eP.symm (c y)) (hℓ t)⟩
  let ψ : range j → A := fun y => if h : (y : X) ∈ range i then φ ⟨y, h, y.2⟩ else 1
  obtain ⟨T, ⟨h1, h2⟩, -⟩ := PathTransport.existsUnique_of_isOpen_union hi.isOpen_range
    hj.isOpen_range hij σ (σ'.gauge ψ) fun {a b} p hp hp' => by
      have h0 : ∀ t, p t ∈ range i ∩ range j := fun t => ⟨hp t, hp' t⟩
      have h := congrArg (fun θ => θ.toFun (p.subtypeMk h0)) hφ
      have ha : a ∈ range i := by simpa using hp 0
      have hb : b ∈ range i := by simpa using hp 1
      rw [PathTransport.gauge_toFun] at h ⊢
      refine ((σ.toFun_congr _ _ fun t => rfl).trans h.symm).trans ?_
      simp only [ψ, dif_pos ha, dif_pos hb]
      rfl
  have key {Y : Type u} [TopologicalSpace Y] (k : C(Y, X)) (θ : PathTransport Y A)
      (hθ : ∀ γ : C(Circle, Y), θ.toFun (circleLoop γ) = T.toFun (circleLoop (k.comp γ))) (y₀ : Y) :
      IsLoopPullback k (θ.holonomyHom y₀) (T.holonomyHom x₀) := fun γ a b ha hb => by
    rw [θ.holonomyHom_of_representsLoop ha, T.holonomyHom_of_representsLoop hb, hθ]
  refine ⟨T.holonomyHom x₀, key i τ (fun γ => ?_) p₀, key j τ' (fun γ => ?_) q₀⟩
  · have h := congrArg (fun θ => θ.toFun (circleLoop ((eP : C(P, range i)).comp γ))) h1
    refine ((τ.toFun_congr _ _ fun t => ?_).trans h.symm).trans (T.toFun_congr _ _ fun t => rfl)
    exact (eP.symm_apply_apply _).symm
  · have h := congrArg (fun θ => θ.toFun (circleLoop ((eQ : C(Q, range j)).comp γ))) h2
    rw [PathTransport.gauge_toFun] at h
    refine (Eq.trans ?_ h.symm).trans (T.toFun_congr _ _ fun t => rfl)
    rw [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
    refine τ'.toFun_congr _ _ fun t => ?_
    exact (eQ.symm_apply_apply _).symm

/-- Paths in a subset that are homotopic by a homotopy in the subset are homotopic there. -/
theorem homotopic_subtypeMk {U : Set X} {x y : X} {p q : Path x y} (F : p.Homotopy q)
    (hF : ∀ z, F z ∈ U) (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) :
    (p.subtypeMk hp).Homotopic (q.subtypeMk hq) :=
  ⟨{ toFun := fun z => ⟨F z, hF z⟩
     continuous_toFun := F.continuous.subtype_mk _
     map_zero_left := fun t => Subtype.ext (F.apply_zero t)
     map_one_left := fun t => Subtype.ext (F.apply_one t)
     prop' := fun s t ht => Subtype.ext (F.prop' s t ht) }⟩

/-- **Characters on a directed union.** A path-connected space is the union of a directed family of
open parts. Characters of the parts with the same values on common loops are the restrictions of one
character of the space. -/
theorem exists_isLoopPullback_directed [PathConnectedSpace X] {ι : Type*} [Nonempty ι]
    {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)] [∀ i, PathConnectedSpace (Y i)]
    {j : ∀ i, C(Y i, X)} (hj : ∀ i, IsOpenEmbedding (j i))
    (hdir : Directed (· ⊆ ·) fun i => range (j i)) (hcov : ⋃ i, range (j i) = univ)
    {y : ∀ i, Y i} {f : ∀ i, FundamentalGroup (Y i) (y i) →* A}
    (hf : ∀ i k (γ : C(Circle, Y i)) (δ : C(Circle, Y k)), (j i).comp γ = (j k).comp δ → ∀ a b,
      RepresentsLoop a γ → RepresentsLoop b δ → f i a = f k b) (x₀ : X) :
    ∃ h : FundamentalGroup X x₀ →* A, ∀ i, IsLoopPullback (j i) (f i) h := by
  classical
  choose τ hτ using fun i => PathTransport.exists_holonomyHom_eq (y i) (f i)
  let e (i) : Y i ≃ₜ range (j i) := (hj i).isEmbedding.toHomeomorph
  have he : ∀ i (z : range (j i)), j i ((e i).symm z) = z := fun i z =>
    congrArg Subtype.val ((e i).apply_symm_apply z)
  let σ (i) : PathTransport (range (j i)) A := (τ i).comap ((e i).symm : C(range (j i), Y i))
  have hK {K : Set X} (hK : IsCompact K) : ∃ i, K ⊆ range (j i) :=
    hK.elim_directed_cover _ (fun i => (hj i).isOpen_range) (hcov ▸ subset_univ K) hdir
  -- the value on a loop does not depend on the part
  have hσ {x : X} (p : Path x x) (i k) (hi : ∀ t, p t ∈ range (j i)) (hk : ∀ t, p t ∈ range (j k)) :
      (σ i).toFun (p.subtypeMk hi) = (σ k).toFun (p.subtypeMk hk) := by
    obtain ⟨ℓ, hℓ⟩ := exists_circleMap p
    have hm (i) (hi : ∀ t, p t ∈ range (j i)) : ∀ z, ℓ z ∈ range (j i) := fun z => by
      obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
      exact hℓ t ▸ hi t
    let γ (i) (hi : ∀ t, p t ∈ range (j i)) : C(Circle, Y i) :=
      ((e i).symm : C(range (j i), Y i)).comp
        ⟨fun z => ⟨ℓ z, hm i hi z⟩, ℓ.continuous.subtype_mk _⟩
    obtain ⟨a, ha⟩ := exists_representsLoop (y i) (γ i hi)
    obtain ⟨b, hb⟩ := exists_representsLoop (y k) (γ k hk)
    have h := hf i k (γ i hi) (γ k hk) (ContinuousMap.ext fun z =>
      (he i ⟨ℓ z, hm i hi z⟩).trans (he k ⟨ℓ z, hm k hk z⟩).symm) a b ha hb
    rw [← hτ, ← hτ, (τ i).holonomyHom_of_representsLoop ha, (τ k).holonomyHom_of_representsLoop hb,
      inv_inj] at h
    refine Eq.trans ?_ (h.trans ?_)
    · exact (τ i).toFun_congr _ _ fun t => congrArg (e i).symm (Subtype.ext (hℓ t).symm)
    · exact (τ k).toFun_congr _ _ fun t => congrArg (e k).symm (Subtype.ext (hℓ t))
  -- the transport of a path, closed up to a loop at `x₀`
  let r (x : X) : Path x₀ x := PathConnectedSpace.somePath x₀ x
  let L {x z : X} (p : Path x z) : Path x₀ x₀ := ((r x).trans p).trans (r z).symm
  choose m hm using fun (x z : X) (p : Path x z) => hK (isCompact_range (L p).continuous)
  let val {x z : X} (p : Path x z) : A :=
    (σ (m x z p)).toFun ((L p).subtypeMk fun t => hm x z p ⟨t, rfl⟩)
  have hval {x z : X} (p : Path x z) (k) (hx : ∀ t, r x t ∈ range (j k))
      (hz : ∀ t, r z t ∈ range (j k)) (hp : ∀ t, p t ∈ range (j k)) : val p =
        (σ k).toFun ((r x).subtypeMk hx) * (σ k).toFun (p.subtypeMk hp) *
          ((σ k).toFun ((r z).subtypeMk hz))⁻¹ := by
    have hxp := Path.trans_mem hx hp
    rw [← PathTransport.toFun_symm, ← (σ k).map_trans, ← (σ k).map_trans,
      ← Path.subtypeMk_symm _ hz (Path.symm_mem hz), ← Path.subtypeMk_trans _ _ hx hp hxp,
      ← Path.subtypeMk_trans _ _ hxp (Path.symm_mem hz) (Path.trans_mem hxp (Path.symm_mem hz))]
    exact hσ (L p) _ k _ _
  let T : PathTransport X A :=
    { toFun := fun p => val p
      map_trans := fun {x w z} p q => by
        obtain ⟨k, hk⟩ := hK ((((isCompact_range (r x).continuous).union
          (isCompact_range (r w).continuous)).union (isCompact_range (r z).continuous)).union
          ((isCompact_range p.continuous).union (isCompact_range q.continuous)))
        simp only [union_subset_iff, range_subset_iff] at hk
        obtain ⟨⟨⟨hx, hw⟩, hz⟩, hp, hq⟩ := hk
        rw [hval p k hx hw hp, hval q k hw hz hq, hval _ k hx hz (Path.trans_mem hp hq),
          Path.subtypeMk_trans p q hp hq, (σ k).map_trans]
        group
      map_homotopic := fun {x z p q} h => by
        obtain ⟨F⟩ := h
        obtain ⟨k, hk⟩ := hK (((isCompact_range (r x).continuous).union
          (isCompact_range (r z).continuous)).union (isCompact_range F.continuous))
        simp only [union_subset_iff, range_subset_iff] at hk
        obtain ⟨⟨hx, hz⟩, hF⟩ := hk
        have hp : ∀ t, p t ∈ range (j k) := fun t => F.apply_zero t ▸ hF (0, t)
        have hq : ∀ t, q t ∈ range (j k) := fun t => F.apply_one t ▸ hF (1, t)
        rw [hval p k hx hz hp, hval q k hx hz hq,
          (σ k).map_homotopic (homotopic_subtypeMk F hF hp hq)] }
  refine ⟨T.holonomyHom x₀, fun i γ a b ha hb => ?_⟩
  obtain ⟨k, hk⟩ := hK ((isCompact_range (r (j i (γ 1))).continuous).union
    (isCompact_range ((j i).comp γ).continuous))
  simp only [union_subset_iff, range_subset_iff] at hk
  rw [← hτ, (τ i).holonomyHom_of_representsLoop ha, T.holonomyHom_of_representsLoop hb]
  refine congrArg _ (Eq.trans ?_
    (hval (circleLoop ((j i).comp γ)) k hk.1 hk.1 fun t => hk.2 _).symm)
  rw [mul_comm, ← mul_assoc, inv_mul_cancel, one_mul,
    ← hσ (circleLoop ((j i).comp γ)) i k (fun t => ⟨_, rfl⟩) fun t => hk.2 _]
  exact (τ i).toFun_congr _ _ fun t => ((e i).symm_apply_apply _).symm

end Published2.SkeinSign

end
