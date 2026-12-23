/-
The bare tori on the tree of a surface with tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.SurfaceTree

/-!
# Bare tori and the tree of a surface

A bare torus of a closed three-manifold that is cut along a surface is a torus of the surface, or
fixes exactly one vertex of the tree of the surface, or fixes none and crosses the surface.  The
numbers of the bare tori of the last two kinds, up to conjugation, are the numbers of the inner tori
and of the thin pairs at one vertex.

## Main results

* `UniversalPairing.IsSurfaceTree.ncard_innerTori`: the bare tori that fix a translate of a vertex.
* `UniversalPairing.IsSurfaceTree.ncard_thinPairs`: the bare tori that cross the surface.
-/

open SimpleGraph MulAction Function Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

attribute [local instance] conjSubgroup

variable {G Γ E V : Type*} [Group G] [Group Γ] [MulAction G E] [MulAction Γ V] {T : SimpleGraph V}

/-- Conjugation keeps bare tori. -/
theorem IsBareTorus.smul {P : Subgroup Γ} (hP : IsBareTorus P) (γ : Γ) : IsBareTorus (γ • P) :=
  hP.map (MulAut.conj γ)

/-- A flat in the image of an injective map is a flat of the first group. -/
theorem IsFlat.comap {P : Subgroup Γ} (hP : IsFlat P) {f : G →* Γ} (hf : Injective f)
    (hPf : P ≤ f.range) : IsFlat (P.comap f) where
  centralizer_eq := by
    ext x
    constructor
    · intro h
      refine hP.centralizer_eq.le (Subgroup.mem_centralizer_iff.2 fun y hy => ?_)
      obtain ⟨y, rfl⟩ := hPf hy
      rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.1 h y hy]
    · exact fun h => Subgroup.mem_centralizer_iff.2 fun y hy =>
        hf (by rw [map_mul, map_mul, (hP.commute hy h).eq])
  not_isCyclic h := hP.not_isCyclic (by
    have e : (P.comap f).map f = P := Subgroup.map_comap_eq_self hPf
    rw [← e]
    exact isCyclic_of_surjective (f.subgroupMap (P.comap f)) (f.subgroupMap_surjective _))

/-- A flat of the stabiliser of a vertex that fixes no other vertex is a flat. -/
theorem IsFlat.map_of_forall {Q : Subgroup G} (hQ : IsFlat Q) {f : G →* Γ} (hf : Injective f)
    {v : V} (hv : f.range = stabilizer Γ v) (h : ∀ u : V, Q.map f ≤ stabilizer Γ u → u = v) :
    IsFlat (Q.map f) where
  centralizer_eq := by
    ext x
    constructor
    · intro hx
      rw [Subgroup.mem_centralizer_iff] at hx
      have hxv : x • v = v := h _ fun y hy => by
        have hyv : y • v = v := by
          obtain ⟨y, -, rfl⟩ := hy
          exact mem_stabilizer_iff.1 (hv.le ⟨y, rfl⟩)
        rw [mem_stabilizer_iff, smul_smul, hx y hy, mul_smul, hyv]
      obtain ⟨x, rfl⟩ := hv.ge hxv
      refine ⟨x, ?_, rfl⟩
      refine hQ.centralizer_eq.le (Subgroup.mem_centralizer_iff.2 fun y hy => hf ?_)
      rw [map_mul, map_mul]
      exact hx _ ⟨y, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨y, hy, rfl⟩
      rw [← map_mul, ← map_mul, (hQ.commute hx hy).eq]
  not_isCyclic h := hQ.not_isCyclic
    (isCyclic_of_surjective (Q.equivMapOfInjective f hf).symm (MulEquiv.surjective _))

/-- The thin overlaps at a vertex. -/
theorem IsVertexModel.map_mem_thinOverlaps {v : V} {f : G →* Γ} {ε : E → V}
    (h : IsVertexModel T v f ε) {K : Subgroup G} :
    K.map f ∈ thinOverlaps Γ T v ↔ K ∈ thinPairs G E := by
  have h1 : ∀ a b : E, stabilizer Γ v ⊓ stabilizer Γ (ε a) ⊓ stabilizer Γ (ε b) = K.map f ↔
      stabilizer G a ⊓ stabilizer G b = K := fun a b => by
    rw [← h.map_inf_stabilizer, (Subgroup.map_injective h.injective).eq_iff]
  have h2 : ∀ x : E, K.map f ⊓ stabilizer Γ (ε x) = ⊥ ↔ K ⊓ stabilizer G x = ⊥ := fun x => by
    have e : (K ⊓ stabilizer G x).map f = K.map f ⊓ stabilizer Γ (ε x) := by
      rw [← h.comap_stabilizer]
      exact SetLike.coe_injective
        (Set.image_inter_preimage f (K : Set G) (stabilizer Γ (ε x) : Set Γ))
    rw [← e, Subgroup.map_eq_bot_iff_of_injective _ h.injective]
  refine and_congr (Subgroup.map_eq_bot_iff_of_injective _ h.injective).not (and_congr ?_ ?_)
  · constructor
    · exact fun H x hx y hy => (H _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩).of_map h.injective
    · rintro H _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (H x hx y hy).map f
  · constructor
    · rintro ⟨a, b, ha, hb, hab, e, hx⟩
      obtain ⟨a, rfl⟩ := h.adj_iff.1 ha
      obtain ⟨b, rfl⟩ := h.adj_iff.1 hb
      exact ⟨a, b, fun e => hab (e ▸ rfl), (h1 a b).1 e, fun x hxa hxb =>
        (h2 x).1 (hx _ (h.adj x) (h.injective_edge.ne hxa) (h.injective_edge.ne hxb))⟩
    · rintro ⟨a, b, hab, e, hx⟩
      refine ⟨ε a, ε b, h.adj a, h.adj b, h.injective_edge.ne hab, (h1 a b).2 e, fun x hx' => ?_⟩
      obtain ⟨x, rfl⟩ := h.adj_iff.1 hx'
      exact fun hxa hxb => (h2 x).2 (hx x (fun e => hxa (e ▸ rfl)) fun e => hxb (e ▸ rfl))

namespace IsSurfaceTree

variable (hT : IsSurfaceTree Γ T) {v : V}
include hT

/-- A bare torus that fixes only one vertex is an inner torus there. -/
theorem comap_mem_innerTori {f : G →* Γ} {ε : E → V} (h : IsVertexModel T v f ε) {P : Subgroup Γ}
    (hP : IsBareTorus P) (hv : ∀ u : V, P ≤ stabilizer Γ u ↔ u = v) :
    P.comap f ∈ innerTori G E := by
  have hPf : P ≤ f.range := h.range_eq.ge.trans' ((hv v).2 rfl)
  refine ⟨hP.toIsFlat.comap h.injective hPf, fun c hc hcP => ?_, fun a ha => ?_⟩
  · refine hP.not_meets _ (hT.isFibreClass_map h hc) ?_
    have := hcP.map f
    rwa [Subgroup.map_comap_eq_self hPf] at this
  · have h1 : P ≤ stabilizer Γ (ε a) := by
      rw [← Subgroup.map_comap_eq_self hPf, Subgroup.map_le_iff_le_comap, h.comap_stabilizer]
      exact ha
    exact (h.adj a).ne' ((hv _).1 h1)

/-- **An inner torus is a bare torus**, and it fixes only one vertex. -/
theorem isBareTorus_map {f : G →* Γ} {ε : E → V} (h : IsVertexModel T v f ε) {Q : Subgroup G}
    (hQ : Q ∈ innerTori G E) :
    IsBareTorus (Q.map f) ∧ ∀ u : V, Q.map f ≤ stabilizer Γ u ↔ u = v := by
  obtain ⟨hQ, hQc, hQa⟩ := hQ
  have huniq : ∀ u : V, Q.map f ≤ stabilizer Γ u ↔ u = v := fun u => by
    have hv : Q.map f ≤ stabilizer Γ v := by
      rw [← h.range_eq]
      exact Subgroup.map_le_range f Q
    refine ⟨fun hu => ?_, fun e => e ▸ hv⟩
    by_contra hne
    obtain ⟨x, hx, hx'⟩ := exists_adj_between hT.isTree (Ne.symm hne)
    obtain ⟨a, rfl⟩ := h.adj_iff.1 hx
    refine hQa a ?_
    rw [← h.comap_stabilizer, ← Subgroup.map_le_iff_le_comap]
    exact fun y hy => smul_eq_of_between hT.isTree hT.adj_smul (hv hy) (hu hy) hx'
  refine ⟨⟨hQ.map_of_forall h.injective h.range_eq fun u => (huniq u).1, ?_⟩, huniq⟩
  rintro c hc ⟨_, ⟨l, hl, rfl⟩, rfl⟩
  obtain ⟨a, -, ha, ha'⟩ := hT.exists_torus h (c := .mk l) hc fun hc => hQc _ hc ⟨l, hl, rfl⟩
  refine hQa a fun q hq => ha' _ ?_
  have := (PowerClass.meets_stabilizer_smul q).2 ha
  rwa [PowerClass.smul_mk, (hQ.commute hq hl).eq, mul_inv_cancel_right] at this

/-- **The bare tori at one vertex.** -/
theorem ncard_innerTori {f : G →* Γ} {ε : E → V} (h : IsVertexModel T v f ε) :
    (orbit Γ '' {P | IsBareTorus P ∧ ∃ γ : Γ, ∀ u : V, P ≤ stabilizer Γ u ↔ u = γ • v}).ncard =
      (orbit G '' innerTori G E).ncard := by
  refine ncard_image_orbit_eq h.range_eq (S := fun P => {u | P ≤ stabilizer Γ u})
    (r := fun P Q => P.comap f = Q) ?_ (fun γ P _ u hu => smul_le_stabilizer hu)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro γ P ⟨hP, δ, hδ⟩
    refine ⟨hP.smul γ, γ * δ, fun u => ?_⟩
    rw [mul_smul, ← inv_smul_eq_iff, ← hδ]
    constructor
    · intro h
      have := smul_le_stabilizer (γ := γ⁻¹) h
      rwa [inv_smul_smul] at this
    · intro h
      have := smul_le_stabilizer (γ := γ) h
      rwa [smul_inv_smul] at this
  · exact fun P ⟨hP, δ, hδ⟩ => ⟨δ, (hδ _).2 rfl⟩
  · rintro P ⟨hP, δ, hδ⟩ hv γ hγ
    exact ⟨1, one_smul _ _, (one_smul _ _).trans (((hδ v).1 hv).trans ((hδ _).1 hγ).symm)⟩
  · rintro P ⟨hP, δ, hδ⟩ hv
    have e := (hδ v).1 hv
    exact ⟨_, hT.comap_mem_innerTori h hP fun u => e.symm ▸ hδ u, rfl⟩
  · intro Q hQ
    obtain ⟨h1, h2⟩ := hT.isBareTorus_map h hQ
    exact ⟨Q.map f, ⟨h1, 1, by simpa using h2⟩, (h2 v).2 rfl,
      Subgroup.comap_map_eq_self_of_injective h.injective Q⟩
  · rintro P - _ _ rfl rfl
    rfl
  · rintro P - P' - hv hv' _ rfl e
    rw [← Subgroup.map_comap_eq_self (h.range_eq.ge.trans' hv),
      ← Subgroup.map_comap_eq_self (h.range_eq.ge.trans' hv'), e]
  · rintro P _ rfl g
    exact comap_smul_subgroup f g P

/-- A bare torus carries a vertex that is fixed by one of its elements to any other one on the same
side. -/
theorem exists_smul_eq_of_even {P : Subgroup Γ} (hP : IsBareTorus P) {k : Γ} (hk : k ∈ P)
    (hk1 : k ≠ 1) {v w : V} (hv : k • v = v) (hw : k • w = w) (hvw : Even (T.dist v w)) :
    ∃ p ∈ P, p • v = w := by
  obtain ⟨n, hn⟩ := hvw
  induction n generalizing v with
  | zero => exact ⟨1, one_mem _, (one_smul _ _).trans (hT.isTree.connected.dist_eq_zero_iff.1 hn)⟩
  | succ n ih =>
    obtain ⟨x, hx, hxd⟩ := exists_between hT.isTree v w (i := 1) (by omega)
    obtain ⟨y, hy, hyd⟩ := exists_between hT.isTree v w (i := 2) (by omega)
    have hxy := hx.dist_eq hT.isTree hy (by omega)
    have hxv : T.Adj x v := (dist_eq_one_iff_adj.1 hxd).symm
    have hxy' : T.Adj x y := dist_eq_one_iff_adj.1 (by omega)
    have hvy : v ≠ y := fun e => by
      rw [← e, dist_self] at hyd
      omega
    have hky := smul_eq_of_between hT.isTree hT.adj_smul hv hw hy
    obtain ⟨⟨p, hp, hpv, -⟩, -⟩ := hT.exists_smul_eq hP hk hk1 hxv hxy' hvy
      (smul_eq_of_between hT.isTree hT.adj_smul hv hw hx) hv hky
    have e : T.dist v y + T.dist y w = T.dist v w := hy
    obtain ⟨q, hq, hqy⟩ := ih hky (by omega)
    exact ⟨q * p, mul_mem hq hp, by rw [mul_smul, hpv, hqy]⟩

/-- A bare torus that meets the stabiliser of a vertex, and is not inside, fixes no vertex. -/
theorem not_le_stabilizer {P : Subgroup Γ} (hP : IsBareTorus P) (hv : P ⊓ stabilizer Γ v ≠ ⊥)
    (hPv : ¬ P ≤ stabilizer Γ v) (u : V) : ¬ P ≤ stabilizer Γ u := fun hu => by
  obtain ⟨a, b, l, ha, hb, hab, hlP, hl, hlv, hla, hlb⟩ := hT.exists_adj hP hv hPv
  obtain ⟨⟨h, hhP, hha, hhv⟩, -⟩ := hT.exists_smul_eq hP hlP hl ha hb hab hlv hla hlb
  exact (PowerClass.isHorizontal_mk hT.isTree hT.adj_smul ha hb hab hha hhv).1 u ⟨h, hu hhP, rfl⟩

/-- **The bare tori that cross the surface.** -/
theorem ncard_thinPairs {f : G →* Γ} {ε : E → V} (h : IsVertexModel T v f ε)
    (hv : ∀ x y, T.Adj x y → (∃ γ : Γ, γ • v = x) ∨ ∃ γ : Γ, γ • v = y) :
    (orbit Γ '' {P | IsBareTorus P ∧ ∀ u : V, ¬ P ≤ stabilizer Γ u}).ncard =
      (orbit G '' thinPairs G E).ncard := by
  have hne : ∀ {P : Subgroup Γ} {u : V}, P ⊓ stabilizer Γ u ≠ ⊥ ↔ ∃ x ∈ P, x ≠ 1 ∧ x • u = u :=
    fun {P u} => by
      rw [ne_eq, Subgroup.eq_bot_iff_forall]
      push Not
      exact ⟨fun ⟨x, hx, hx1⟩ => ⟨x, hx.1, hx1, hx.2⟩, fun ⟨x, hx, hx1, hxu⟩ => ⟨x, ⟨hx, hxu⟩, hx1⟩⟩
  refine ncard_image_orbit_eq h.range_eq (S := fun P => {u | P ⊓ stabilizer Γ u ≠ ⊥})
    (r := fun P Q => P.comap f = Q) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro γ P ⟨hP, hu⟩
    refine ⟨hP.smul γ, fun u h => hu (γ⁻¹ • u) ?_⟩
    have := smul_le_stabilizer (γ := γ⁻¹) h
    rwa [inv_smul_smul] at this
  · rintro γ P - u hu
    obtain ⟨x, hxP, hx, hxu⟩ := hne.1 hu
    exact hne.2 ⟨γ * x * γ⁻¹, ⟨x, hxP, rfl⟩, by simpa using hx, by simp [mul_smul, hxu]⟩
  · rintro P ⟨hP, hu⟩
    obtain ⟨w, hw⟩ := hP.toIsFlat.exists_inf_stabilizer_ne_bot hT.isTree hT.adj_smul hT.eq_one
    obtain ⟨a, b, l, ha, hb, hab, hlP, hl, hlv, hla, hlb⟩ := hT.exists_adj hP hw (hu w)
    rcases hv w a ha with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
    · exact ⟨γ, hw⟩
    · exact ⟨γ, hne.2 ⟨l, hlP, hl, hla⟩⟩
  · rintro P ⟨hP, hu⟩ hv γ hγ
    obtain ⟨k, hk, hk1, hkγ⟩ := hne.1 hγ
    obtain ⟨p, hp, hpv⟩ := hT.exists_smul_eq_of_even hP hk hk1
      (hT.inf_stabilizer_le hP hv (hu v) (γ • v) ⟨hk, hkγ⟩) hkγ (hT.even_dist γ v)
    refine ⟨p, ?_, hpv⟩
    ext x
    rw [mem_smul_subgroup]
    constructor
    · intro hx
      have := mul_mem (mul_mem hp hx) (inv_mem hp)
      simpa [mul_assoc] using this
    · exact fun hx => mul_mem (mul_mem (inv_mem hp) hx) hp
  · rintro P ⟨hP, hu⟩ hv
    have e : (P.comap f).map f = P ⊓ stabilizer Γ v := by
      rw [Subgroup.map_comap_eq, h.range_eq, inf_comm]
    exact ⟨_, h.map_mem_thinOverlaps.1 (e ▸ (hT.bijOn_inf_stabilizer v).mapsTo ⟨hP, hv, hu v⟩), rfl⟩
  · intro Q hQ
    obtain ⟨P, ⟨hP, hv, hPv⟩, e⟩ := (hT.bijOn_inf_stabilizer v).surjOn (h.map_mem_thinOverlaps.2 hQ)
    refine ⟨P, ⟨hP, hT.not_le_stabilizer hP hv hPv⟩, hv, Subgroup.map_injective h.injective ?_⟩
    rw [Subgroup.map_comap_eq, h.range_eq, inf_comm]
    exact e
  · rintro P - _ _ rfl rfl
    rfl
  · rintro P ⟨hP, hu⟩ P' ⟨hP', hu'⟩ hv hv' _ rfl e
    refine (hT.bijOn_inf_stabilizer v).injOn ⟨hP, hv, hu v⟩ ⟨hP', hv', hu' v⟩ ?_
    have := congrArg (Subgroup.map f) e
    rw [Subgroup.map_comap_eq, Subgroup.map_comap_eq, h.range_eq, inf_comm, inf_comm _ P] at this
    exact this.symm
  · rintro P _ rfl g
    exact comap_smul_subgroup f g P

end IsSurfaceTree

end UniversalPairing
