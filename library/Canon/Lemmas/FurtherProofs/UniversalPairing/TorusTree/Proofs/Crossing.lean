/-
The pieces of a closed manifold that cross the boundary of a part.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.NextMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.RigidTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.SurfaceTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.CuspVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Regions

/-!
# Pieces that cross the boundary of a part

A closed manifold is the union of a part and other parts.  It is cut along the tori of the part and
further tori.  We show that the piece at a torus of an outer vertex of the part crosses the boundary
of the part at this vertex.  So it can be seen in the boundary.

## Main definitions

* `UniversalPairing.IsSeamMap`: the components of the boundary and their vertices.

## Main results

* `UniversalPairing.IsSeamMap.exists_between`: regions cross the boundary in their own vertices.
* `UniversalPairing.IsSeamMap.exists_smul_eq_of_isSeifertVertex`: Seifert pieces cross the boundary.
* `UniversalPairing.IsSeamMap.exists_not_commute_of_isLatticeVertex`: so do hyperbolic pieces.
* `UniversalPairing.IsSeamMap.eq_of_not_commute`: a hyperbolic piece that crosses the boundary at a
  vertex is on the side of this vertex.
* `UniversalPairing.IsSeamMap.exists_isSeifertVertex_of_smul_eq`: elements of a torus that belong to
  the boundary are fibres.
* `UniversalPairing.IsSeamMap.exists_isSeifertVertex_of_leaf`: the two sides of a boundary torus.
-/

open Function SimpleGraph MulAction Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

section Unsplit

variable {G : Type*} [Group G] {V : Type} [MulAction G V] {T : SimpleGraph V}

/-- A subgroup lives at the translates of a vertex by its elements if it lives at the vertex. -/
theorem LivesAt.smul {H : Subgroup G} {v : V} (h : LivesAt H v) {x : G} (hx : x ∈ H) :
    LivesAt H (x • v) := by
  obtain ⟨g, hg, k, hk, hgv, hkv, hgk⟩ := h
  have key : ∀ {g : G}, g • v = v → (x * g * x⁻¹) • x • v = x • v := fun e => by
    rw [mul_smul, mul_smul, inv_smul_smul, e]
  refine ⟨x * g * x⁻¹, H.mul_mem (H.mul_mem hx hg) (H.inv_mem hx), x * k * x⁻¹,
    H.mul_mem (H.mul_mem hx hk) (H.inv_mem hx), key hgv, key hkv, fun h => hgk ?_⟩
  have h1 := h.map (MulAut.conj x⁻¹).toMonoidHom
  simpa [mul_assoc] using h1

/-- **An unsplit subgroup lives at a vertex** if a part of it fixes the vertex and no other vertex
at which the subgroup lives. -/
theorem IsUnsplit.livesAt_of_forall (hT : T.IsTree) (hadj : PreservesAdj G T) {H : Subgroup G}
    (hH : IsUnsplit H) {E : Subgroup G} (hE : E ≤ H) {v : V} (hv : E ≤ stabilizer G v)
    (hEv : ∀ w, E ≤ stabilizer G w → LivesAt H w → w = v) : LivesAt H v := by
  classical
  obtain ⟨w₀, hw₀⟩ := hH.exists_livesAt hT hadj
  have hex : ∃ n, ∃ w, LivesAt H w ∧ T.dist v w = n := ⟨_, w₀, hw₀, rfl⟩
  obtain ⟨w, hw, hwn⟩ := Nat.find_spec hex
  have hmin : ∀ z, LivesAt H z → T.dist v w ≤ T.dist v z := fun z hz =>
    hwn ▸ Nat.find_min' hex ⟨z, hz, rfl⟩
  refine hEv w (fun e he => ?_) hw ▸ hw
  by_contra hne
  have hpos : 1 ≤ T.dist w (e • w) := Nat.one_le_iff_ne_zero.2 fun h =>
    hne (hT.connected.dist_eq_zero_iff.1 h).symm
  obtain ⟨z, hz, hz1⟩ := exists_between hT w (e • w) hpos
  have hzL := hH.livesAt_of_between hT hadj hw (hw.smul (hE he)) hz
  have hd : T.dist v (e • w) = T.dist v w := by
    conv_lhs => rw [← show e • v = v from hv he]
    exact Canon.TreePotential.dist_smul hT hadj e v w
  have h1 := hmin z hzL
  obtain ⟨W, hW⟩ := hT.connected.exists_walk_length_eq_dist w v
  obtain ⟨W', hW'⟩ := hT.connected.exists_walk_length_eq_dist v (e • w)
  have hzs := hz.mem_support hT (W.append W')
  rw [Walk.mem_support_append_iff] at hzs
  rcases hzs with h | h
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 h
    have h2 := (dist_getVert hT W hW hi).2
    rw [Between, dist_comm (v := v), dist_comm (u := w) (v := v)] at h2
    omega
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 h
    have h2 := (dist_getVert hT W' hW' hi).2
    rw [Between] at h2
    exact hT.dist_ne_of_adj v (dist_eq_one_iff_adj.1 hz1) (by omega)

end Unsplit

/-- The group of an edge of a tree of tori is a torus group. -/
theorem IsTorusTree.isTorusGroup {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V}
    (hT : IsTorusTree X T) {v w : V} (hvw : T.Adj v w) :
    IsTorusGroup (stabilizer X v ⊓ stabilizer X w) where
  commute x hx y hy := hT.isCommutativeTree.commute hvw x y hx.1 hx.2 hy.1 hy.2
  exists_ne := by
    obtain ⟨x, hx, hxe, -⟩ := hT.exists_mk_ne hvw (.mk 1)
    obtain ⟨y, hy, hye, hxy⟩ := hT.exists_mk_ne hvw (.mk x)
    exact ⟨x, hxe, y, hye, hx, hy, hxy.symm⟩

variable {G V Q E : Type*} {Γ U N : Type} [Group G] [Group Γ] [MulAction G V] [MulAction Γ U]
  [MulAction Γ Q] [MulAction G E] [MulAction Γ N]

/-- **The boundary of a part** of a closed manifold.  The manifold is cut along the boundary, with
the tree `S`.  The part is the vertex `o` of this tree, and `ε` gives the edges there.  The
component `e` of the boundary belongs to the vertex `τ e` of the tree `T` of the part.  The other
parts at the boundary are not cut along tori: each of them belongs to one region. -/
structure IsSeamMap (f : G →* Γ) (T : SimpleGraph V) (r : V → Q) (S : SimpleGraph N) (o : N)
    (ε : E → N) (τ : E → V) : Prop extends IsVertexModel S o f ε where
  isTree : S.IsTree
  smul_adj : PreservesAdj Γ S
  region_eq {e e' : E} {g : Γ} : ε e = g • ε e' → r (τ e) = g • r (τ e')
  smul_ne (g : Γ) (e : E) : g • o ≠ ε e
  exists_smul_eq {e : E} {z : N} : S.Adj (ε e) z → ∃ g : Γ, g • o = z
  /-- A torus of the part is in no other part, or it is a torus of the boundary. -/
  eq_or {a b : V} {w : N} : T.Adj a b → (stabilizer G a ⊓ stabilizer G b).map f ≤ stabilizer Γ w →
    w = o ∨ ∃ e, ε e = w ∧ (τ e = a ∨ τ e = b) ∧
      ∀ x ∈ stabilizer G (τ e), ∀ y ∈ stabilizer G (τ e), Commute x y

namespace IsSeamMap

variable {f : G →* Γ} {T : SimpleGraph V} {R : SimpleGraph U} {u : V → V → U} {r : V → Q}
  {κ : U → Q} {S : SimpleGraph N} {o : N} {ε : E → N} {τ : E → V}
  (hS : IsSeamMap f T r S o ε τ) (h : IsSideMap f T R u r κ)
include hS h

/-- A part that is a translate of `o` is on one side of each torus of `o`. -/
theorem mem_half (hT : T.IsTree) (hR : R.IsTree) (hadj : PreservesAdj Γ R) {a b : V}
    (hab : T.Adj a b) {g : Γ} (hg : g • o ≠ o) {c d : V}
    (hc : ∀ x, κ x = g • r c → x ∈ half R (u b a) (u a b)) {x : U} (hx : κ x = g • r d) :
    x ∈ half R (u b a) (u a b) := by
  obtain ⟨W⟩ := hT.connected c d
  induction W generalizing x with
  | nil => exact hc x hx
  | @cons c e d hce W ih =>
    refine ih (fun y hy => ?_) hx
    have h1 := hc (g • u c e) (by rw [h.smul_region, h.region_side hce])
    refine h.mem_half_of_region_eq hR (h.adj hab.symm) (h.ne_region hab.symm) (x := g • u e c)
      (by rw [h.smul_region, h.region_side hce.symm, hy])
      (half_step h1 (hadj g (h.adj hce)) fun e' => ?_)
    refine (hS.eq_or hab (w := g • o) ?_).elim hg fun ⟨e, he, _⟩ => hS.smul_ne g e he.symm
    rintro _ ⟨z, hz, rfl⟩
    have h1 := (h.stabilizer_eq hab).ge ⟨z, hz, rfl⟩
    have h2 : f z • g • u c e = g • u c e ∧ f z • g • u e c = g • u e c := by
      rcases Sym2.eq_iff.1 e' with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3]
      exacts [⟨h1.2, h1.1⟩, h1]
    have key {y : U} (hy : f z • g • y = g • y) : (g⁻¹ * f z * g) • y = y := by
      rw [mul_smul, mul_smul, hy, inv_smul_smul]
    obtain ⟨y, -, hy⟩ := (h.stabilizer_eq hce).le (x := g⁻¹ * f z * g) ⟨key h2.1, key h2.2⟩
    have h3 := hS.smul_eq y
    rwa [hy, mul_smul, mul_smul, inv_smul_eq_iff] at h3

/-- **Regions that cross the boundary.**  A region of the part at `o` that belongs to another
translate of this part, too, crosses the boundary of the part in its own vertex. -/
theorem exists_between (hT : T.IsTree) (hR : R.IsTree) (hadj : PreservesAdj Γ R) {a c : V} {g : Γ}
    (hg : g • r c = r a) (hne : g • o ≠ o) : ∃ e, τ e = a ∧ Between S o (g • o) (ε e) := by
  obtain ⟨w, hw, hgw⟩ := exists_mem_half hS.isTree hne
  obtain ⟨e, rfl⟩ := hS.adj_iff.1 hw
  refine ⟨e, ?_, (between_of_mem_half hS.isTree hw.symm hgw (self_mem_half _ _)).symm⟩
  by_contra hea
  obtain ⟨b, hab, hb⟩ := exists_mem_half hT hea
  suffices key : ∀ w ∈ half S (ε e) o,
      (∀ g : Γ, g • o = w → ∀ c x, κ x = g • r c → x ∈ half R (u b a) (u a b)) ∧
      ∀ (g : Γ) e', g • ε e' = w → ∀ x, κ x = g • r (τ e') → x ∈ half R (u b a) (u a b) from
    notMem_half_symm hR (h.adj hab) (self_mem_half _ _)
      ((key _ hgw).1 g rfl c _ (by rw [hg, h.region_side hab]))
  intro w hw'
  have hw'' : Relation.ReflTransGen (S.deleteEdges {s(ε e, o)}).Adj (ε e) w :=
    (SimpleGraph.reachable_iff_reflTransGen _ _).1 hw'
  induction hw'' with
  | refl =>
    refine ⟨fun g hg => (hS.smul_ne g e hg).elim, fun g e' he x hx => ?_⟩
    exact h.mem_half_of_mem_half hR hab hb (hx.trans (hS.region_eq he.symm).symm)
  | @tail w w' hw hww' ih =>
    replace ih := ih ((SimpleGraph.reachable_iff_reflTransGen _ _).2 hw)
    have hadj' := (deleteEdges_adj.1 hww').1
    have step {g : Γ} {w : N} (hw : S.Adj w (g • o)) : ∃ e', g • ε e' = w := by
      have h1 := hS.smul_adj g⁻¹ hw.symm
      rw [inv_smul_smul] at h1
      obtain ⟨e', he'⟩ := hS.adj_iff.1 h1
      exact ⟨e', by rw [he', smul_inv_smul]⟩
    refine ⟨?_, ?_⟩
    · rintro g rfl c x hx
      obtain ⟨e', rfl⟩ := step hadj'
      refine hS.mem_half h hT hR hadj hab ?_ (ih.2 g e' rfl) hx
      rintro h1
      rw [h1] at hw'
      exact right_notMem_half hS.isTree (hS.toIsVertexModel.adj e).symm hw'
    · rintro g e' rfl x hx
      obtain ⟨k, hk⟩ : ∃ k : Γ, k • o = w := by
        have h1 := hS.smul_adj g⁻¹ hadj'.symm
        rw [inv_smul_smul] at h1
        obtain ⟨k, hk⟩ := hS.exists_smul_eq h1
        exact ⟨g * k, by rw [mul_smul, hk, smul_inv_smul]⟩
      subst hk
      obtain ⟨e'', he''⟩ := step hadj'.symm
      refine ih.1 k rfl (τ e'') x (hx.trans ?_)
      rw [hS.region_eq (g := g⁻¹ * k) (e := e') (e' := e'') (by
        rw [mul_smul, he'', inv_smul_smul]), mul_smul, smul_inv_smul]

section Kinds

variable (hT : IsTorusTree G T) (hR : IsTorusTree Γ R) {a b : V} (hab : T.Adj a b)
include hT hR hab

/-- **Seifert pieces at an outer vertex** cross the boundary of the part, and so do their fibres. -/
theorem exists_smul_eq_of_isSeifertVertex (ha : IsCuspVertex G T a) {t : Γ}
    (hu : IsSeifertVertex R (u a b) t) : ∃ e, τ e = a ∧ t • o = o ∧ t • ε e = ε e := by
  have hadj : PreservesAdj Γ R := fun g _ _ => hR.smul_adj g
  have hadjT : PreservesAdj G T := fun g _ _ => hT.smul_adj g
  obtain ⟨l, hl, rfl⟩ := (h.stabilizer_eq hab).le ⟨hu.smul_eq, hu.smul_eq_of_adj (h.adj hab)⟩
  obtain ⟨g, hg, hgo⟩ : ∃ g : Γ, g • u a b = u a b ∧ g • o ≠ o := by
    by_contra! hall
    obtain ⟨g, hg, hgb⟩ : ∃ g : Γ, g • u a b = u a b ∧ g • u b a ≠ u b a := by
      by_contra! hall
      obtain ⟨g, k, hg, hk, hgk⟩ := hu.exists_not_commute
      exact hgk (hR.isCommutativeTree.commute (h.adj hab) g k hg (hall g hg) hk (hall k hk))
    obtain ⟨x, rfl⟩ := hS.range_eq.ge (hall g hg)
    have hxa : x • a = a := h.smul_eq_of_region hR.isTree hT.isTree hadjT hab (by
      rw [← h.region_side hab, ← h.smul_region, hg])
    have hxb : T.Adj a (x • b) := by simpa only [hxa] using hadjT x hab
    refine hgb ?_
    rw [← h.smul_side x hab.symm, hxa, ← ha.eq_of_smul_eq hab hxb (x := l)
      (fun h1 => hu.ne_one (by rw [h1, map_one])) hl.1 hl.2 ?_]
    have h1 : R.Adj (u a b) (f x • u b a) := by simpa only [hg] using hadj (f x) (h.adj hab)
    obtain ⟨l', hl', e⟩ := (h.stabilizer_eq hxb).le (x := f l) (by
      have h2 := h.smul_side x hab
      have h3 := h.smul_side x hab.symm
      rw [hxa] at h2 h3
      rw [h2, h3, hg]
      exact ⟨hu.smul_eq, hu.smul_eq_of_adj h1⟩)
    rw [← hS.injective e]
    exact hl'.2
  obtain ⟨e, he, heg⟩ := hS.exists_between h hT.isTree hR.isTree hadj (a := a) (c := a) (g := g)
    (by rw [← h.region_side hab, ← h.smul_region, hg]) hgo
  have hlo : f l • o = o := hS.smul_eq l
  refine ⟨e, he, hlo, smul_eq_of_between hS.isTree hS.smul_adj hlo ?_ heg⟩
  rw [show f l • g • o = g • (g⁻¹ * f l * g⁻¹⁻¹) • o by simp [mul_smul]]
  rcases hu.isFibreOf.2 g⁻¹ (inv_mem hg) with h1 | h1
  · rw [h1, hlo]
  · rw [h1, inv_smul_eq_iff.2 hlo.symm]

variable
  (hV : ∀ v, IsLatticeVertex Γ R v ∨ (∃ t : Γ, IsSeifertVertex R v t) ∨ IsKleinVertex Γ R v)
  (hKK : ∀ ⦃v w⦄, R.Adj v w → IsKleinVertex Γ R v → ¬ IsKleinVertex Γ R w)
include hV hKK

/-- A hyperbolic piece at an outer vertex is not contained in the part. -/
theorem exists_smul_ne_of_isLatticeVertex (ha : IsCuspVertex G T a)
    (hu : IsLatticeVertex Γ R (u a b)) {e : E} (he : τ e = a) {k : Γ} (hk : k • ε e = ε e)
    (hko : k • o ≠ o) : ∃ g : Γ, g • u a b = u a b ∧ g • o ≠ o := by
  have hadjT : PreservesAdj G T := fun g _ _ => hT.smul_adj g
  have hnK : ¬ IsKleinVertex Γ R (u a b) := fun hK => by
    obtain ⟨t, ht, h1⟩ := hK.exists_isFibreOf hR
    exact ht (hu.eq_one_of_isFibreOf h1)
  by_contra! hall
  refine hko (hall k (h.eq_side_of_region_eq hR.isTree hab (fun w hw hwr => ?_) ?_))
  · have hP := hR.isTorusGroup hw
    have hPr : stabilizer Γ (u a b) ⊓ stabilizer Γ w ≤ f.range := fun g hg =>
      hS.range_eq.ge (hall g hg.1)
    have hPa : (stabilizer Γ (u a b) ⊓ stabilizer Γ w).comap f ≤ stabilizer G a := fun x hx =>
      h.smul_eq_of_region hR.isTree hT.isTree hadjT hab (by
        rw [← h.region_side hab, ← h.smul_region, show f x • u a b = u a b from hx.1])
    obtain ⟨c, hac, hc⟩ := ha.exists_edge (.subgroupOf (.comap f _) _) ((hR.edge hw).map fun e =>
      (Subgroup.subgroupOfEquivOfLe hPa).trans
        ((Subgroup.equivMapOfInjective _ f hS.injective).trans
          ((MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self hPr)).trans e)))
    have hPc : stabilizer Γ (u a b) ⊓ stabilizer Γ w ≤ stabilizer Γ (u c a) := fun g hg => by
      obtain ⟨x, rfl⟩ := hPr hg
      exact ((h.stabilizer_eq hac).ge ⟨x, ⟨hPa hg, hc ⟨x, hPa hg⟩ hg⟩, rfl⟩).2
    have hcr : κ (u c a) ≠ r a := by
      rw [h.region_side hac.symm]
      exact h.region_ne hac.symm
    have hd : R.dist (u a b) (u c a) = R.dist w (u c a) + 1 ∨
        R.dist w (u c a) = R.dist (u a b) (u c a) + 1 := by
      have h1 := hR.isTree.dist_ne_of_adj (u c a) hw
      have h2 := hw.diff_dist_adj (u := u c a)
      rw [dist_comm (u := u c a) (v := u a b), dist_comm (u := u c a) (v := w)] at h1 h2
      omega
    rcases hd with hd | hd
    · rcases hP.eq_or_of_dist hR hV hKK hw hd inf_le_left inf_le_right hPc with h3 | ⟨hK, h3⟩
      · exact hcr (by rw [h3, hwr])
      · obtain ⟨⟨g, hgw, hg, -⟩, -⟩ := hK.exists_swap hR hw.symm h3 fun e =>
          hcr (by rw [← e, h.region_side hab])
        refine hcr ?_
        rw [← hg, h.smul_region, h.region_side hab, ← hwr, ← h.smul_region, hgw]
    · rcases hP.eq_or_of_dist hR hV hKK hw.symm hd inf_le_right inf_le_left hPc with h3 | h3
      · exact hcr (by rw [h3, h.region_side hab])
      · exact hnK h3.1
  · rw [h.smul_region, h.region_side hab, ← he, ← hS.region_eq hk.symm]

/-- **Hyperbolic pieces at an outer vertex** cross the boundary of the part in a subgroup that is
not commutative. -/
theorem exists_not_commute_of_isLatticeVertex (ha : IsCuspVertex G T a)
    (hu : IsLatticeVertex Γ R (u a b)) {e : E} (he : τ e = a) {k : Γ} (hk : k • ε e = ε e)
    (hko : k • o ≠ o) {x y : G} (hx : x • a = a) (hy : y • a = a) (hxy : ¬ Commute x y) :
    ∃ e, τ e = a ∧ ∃ g k : Γ, g • u a b = u a b ∧ k • u a b = u a b ∧ (g • o = o ∧ g • ε e = ε e) ∧
      (k • o = o ∧ k • ε e = ε e) ∧ ¬ Commute g k := by
  have hadj : PreservesAdj Γ R := fun g _ _ => hR.smul_adj g
  obtain ⟨g, hg, hgo⟩ := hS.exists_smul_ne_of_isLatticeVertex h hT hR hab hV hKK ha hu he hk hko
  have hlive : LivesAt (stabilizer Γ (u a b)) o := by
    refine hu.isUnsplit.livesAt_of_forall hS.isTree hS.smul_adj
      ((h.stabilizer_eq hab).ge.trans inf_le_left)
      ((Subgroup.map_le_range _ _).trans hS.range_eq.le) fun w hw hl => ?_
    rcases hS.eq_or hab hw with rfl | ⟨e, rfl, rfl | he, hcomm⟩
    · rfl
    · exact (hxy (hcomm x hx y hy)).elim
    · obtain ⟨g, hg, k, hk, hge, hke, hgk⟩ := hl
      have key {g : Γ} (hg : g • u a b = u a b) (hge : g • ε e = ε e) :=
        h.smul_side_eq hR.isTree hadj hab.symm (self_mem_half _ _) hg
          (by rw [← he, ← hS.region_eq hge.symm])
      exact (hgk (hR.isCommutativeTree.commute (h.adj hab) g k hg (key hg hge).1 hk
        (key hk hke).1)).elim
  obtain ⟨e, he, heg⟩ := hS.exists_between h hT.isTree hR.isTree hadj (a := a) (c := a) (g := g)
    (by rw [← h.region_side hab, ← h.smul_region, hg]) hgo
  obtain ⟨g, hg, k, hk, hgo, hge, hko, hke, hgk⟩ := hu.isUnsplit.exists_not_commute_of_livesAt
    hS.isTree hS.smul_adj hlive (hlive.smul hg) (hS.toIsVertexModel.adj e) heg
  exact ⟨e, he, g, k, hg, hk, ⟨hgo, hge⟩, ⟨hko, hke⟩, hgk⟩

omit hT hKK in
/-- **Hyperbolic pieces next to a torus** that cross the boundary at a vertex in a subgroup which is
not commutative belong to the side of this vertex. -/
theorem eq_of_not_commute (hK : ¬ IsKleinVertex Γ R (u a b)) {w : U}
    (hw : stabilizer Γ (u a b) ⊓ stabilizer Γ (u b a) ≤ stabilizer Γ w) {e : E} (he : τ e = a)
    {g k : Γ} (hg : g • w = w) (hk : k • w = w) (hge : g • ε e = ε e) (hke : k • ε e = ε e)
    (hgk : ¬ Commute g k) : w = u a b := by
  have hadj : PreservesAdj Γ R := fun g _ _ => hR.smul_adj g
  by_contra hne
  obtain ⟨c, hc, hwc⟩ := exists_mem_half hR.isTree hne
  obtain rfl | hcb := eq_or_ne c (u b a)
  · have key {g : Γ} (hg : g • w = w) (hge : g • ε e = ε e) :=
      h.smul_side_eq hR.isTree hadj hab hwc hg (by rw [← he, ← hS.region_eq hge.symm])
    exact hgk (hR.isCommutativeTree.commute (h.adj hab) g k (key hg hge).1 (key hg hge).2
      (key hk hke).1 (key hk hke).2)
  · exact hK ((hR.isTorusGroup (h.adj hab)).isKleinVertex hV (h.adj hab) hc hcb.symm inf_le_left
      inf_le_right fun g hg => (smul_eq_of_mem_half hR.isTree hadj hc (self_mem_half _ _) hwc hg.1
        (hw hg)).2)

omit hT hV hKK in
/-- A region that crosses the boundary is no Klein vertex. -/
theorem not_isKleinVertex {e : E} (he : τ e = a) {g k : Γ} (hg : g • ε e = ε e)
    (hk : k • ε e = ε e) (hgk : ¬ Commute (g * g) (k * k)) : ¬ IsKleinVertex Γ R (u a b) :=
  fun hK => hgk (h.commute_mul_self hR hab hK (by rw [← he, ← hS.region_eq hg.symm])
    (by rw [← he, ← hS.region_eq hk.symm]))

omit hKK in
/-- **Annuli from a torus to the boundary.**  The other part at the component `e` is a mirror image.
An element of a torus that belongs to this component is a fibre of the piece at the torus. -/
theorem exists_isSeifertVertex_of_smul_eq (hK : ¬ IsKleinVertex Γ R (u a b)) {e : E}
    (he : τ e = a) {f' : G →* Γ} {ε' : E → N} (hf' : IsVertexModel S (ε e) f' ε') (he' : ε' e = o)
    (hff' : ∀ x ∈ stabilizer G e, f' x = f x) {x y : G} (hx : x • a = a) (hy : y • a = a)
    (hxy : ¬ Commute x y) {l : G} (hl : l ≠ 1) (hla : l • a = a) (hlb : l • b = b)
    (hle : l • e = e) : ∃ t, IsSeifertVertex R (u a b) t ∧ PowerClass.mk (f l) = .mk t := by
  obtain ⟨z, hz, hze⟩ : ∃ z ∈ stabilizer G a ⊓ stabilizer G b, f z • ε e ≠ ε e := by
    by_contra! hall
    obtain h1 | ⟨e', h1, -, h2⟩ := hS.eq_or hab (w := ε e) (by
      rintro _ ⟨z, hz, rfl⟩
      exact hall z hz)
    · exact hS.smul_ne 1 e (by rw [one_smul, h1])
    · obtain rfl := hS.injective_edge h1
      exact hxy (h2 x (he ▸ hx) y (he ▸ hy))
  have hlu := (h.stabilizer_eq hab).ge ⟨l, ⟨hla, hlb⟩, rfl⟩
  have hzr : f' z • r a = r a := by rw [← he, ← hS.region_eq (hf'.smul_eq z).symm]
  have hlz {y : U} (hy : f l • y = y) : f l • f' z • y = f' z • y := by
    rw [← hff' l hle, ← mul_smul, ← map_mul, (hT.isCommutativeTree.commute hab l z hla hlb hz.1
      hz.2).eq, map_mul, mul_smul, hff' l hle, hy]
  have hadj : PreservesAdj Γ R := fun g _ _ => hR.smul_adj g
  have hne : f' z • u a b = u a b → f' z • u b a ≠ u b a := fun h1 h2 => hze <| by
    obtain ⟨y, -, hy⟩ := (h.stabilizer_eq hab).le ⟨h1, h2⟩
    have h3 := hS.smul_eq y
    rw [hy, ← he', ← hf'.smul_edge] at h3
    rw [← hS.smul_edge, hf'.injective_edge h3]
  obtain ⟨w, hw, hwb, hlw⟩ := h.exists_adj_smul_eq hR.isTree hadj hab hlu.1
    (hadj (f' z) (h.adj hab)) (by rw [h.smul_region, h.region_side hab, hzr]) (hlz hlu.1)
    (hlz hlu.2) hne
  exact UniversalPairing.exists_isSeifertVertex_of_smul_eq (hV _) hK hw (h.adj hab) hwb
    ((map_ne_one_iff f hS.injective).2 hl) hlu.1 hlw hlu.2

omit hKK in
/-- **Tori of the boundary.**  If the piece on the other side of a torus of the boundary is a
Seifert piece, then so is that on the side of the part, and they have one fibre. -/
theorem exists_isSeifertVertex_of_leaf (hleaf : ∀ c, T.Adj a c → c = b) {e : E}
    (he : ∀ e', τ e' = a ↔ e' = e)
    (hmir : ∀ e, ∃ (f' : G →* Γ) (ε' : E → N), IsVertexModel S (ε e) f' ε' ∧ ε' e = o ∧
      ∀ x ∈ stabilizer G e, f' x = f x) (hK : ¬ IsKleinVertex Γ R (u b a)) {x y : G}
    (hx : x • b = b) (hy : y • b = b) (hxy : ¬ Commute x y) {t : Γ}
    (hu : IsSeifertVertex R (u a b) t) :
    ∃ s, IsSeifertVertex R (u b a) s ∧ PowerClass.mk t = .mk s := by
  have hadj : PreservesAdj Γ R := fun g _ _ => hR.smul_adj g
  have hadjT : PreservesAdj G T := fun g _ _ => hT.smul_adj g
  obtain ⟨l, hl, rfl⟩ := (h.stabilizer_eq hab).le ⟨hu.smul_eq, hu.smul_eq_of_adj (h.adj hab)⟩
  have hl1 : l ≠ 1 := fun h1 => hu.ne_one (by rw [h1, map_one])
  have hle : l • e = e := (he _).1 <| h.region_injective hR.isTree hT.isTree <| by
    rw [hS.region_eq (hS.smul_edge l e), (he e).2 rfl, ← h.region_smul hadjT hab, hl.1]
  have hlo : f l • o = o := hS.smul_eq l
  have hlε : f l • ε e = ε e := by rw [← hS.smul_edge, hle]
  obtain ⟨g, hg, hgb⟩ : ∃ g : Γ, g • u a b = u a b ∧ g • u b a ≠ u b a := by
    by_contra! hall
    obtain ⟨g, k, hg, hk, hgk⟩ := hu.exists_not_commute
    exact hgk (hR.isCommutativeTree.commute (h.adj hab) g k hg (hall g hg) hk (hall k hk))
  have hgr : g • r a = r a := by rw [← h.region_side hab, ← h.smul_region, hg]
  have hgo : g • o ≠ o := fun hgo => hgb <| by
    obtain ⟨x, rfl⟩ := hS.range_eq.ge hgo
    have hxa : x • a = a := h.smul_eq_of_region hR.isTree hT.isTree hadjT hab hgr
    rw [← h.smul_side x hab.symm, hxa, hleaf (x • b) (by simpa only [hxa] using hadjT x hab)]
  have hlg : f l • g • o = g • o := by
    rw [show f l • g • o = g • (g⁻¹ * f l * g⁻¹⁻¹) • o by simp [mul_smul]]
    rcases hu.isFibreOf.2 g⁻¹ (inv_mem hg) with h1 | h1
    · rw [h1, hlo]
    · rw [h1, inv_smul_eq_iff.2 hlo.symm]
  obtain ⟨e', he', heg⟩ := hS.exists_between h hT.isTree hR.isTree hadj hgr hgo
  obtain rfl := (he e').1 he'
  -- the edge behind the torus, and its mirror image
  obtain ⟨z, hz, hgz⟩ := exists_mem_half hS.isTree (hS.smul_ne g e')
  have hzo : z ≠ o := by
    rintro rfl
    have h1 := between_of_mem_half hS.isTree hz.symm hgz (self_mem_half _ _)
    have h2 := dist_eq_one_iff_adj.2 hz.symm
    have h3 : S.dist (g • z) z = S.dist z (g • z) := dist_comm
    have h4 : S.dist (g • z) (ε e') = S.dist (ε e') (g • z) := dist_comm
    rw [Between] at h1 heg
    omega
  obtain ⟨f', ε', hf', he'', hff'⟩ := hmir e'
  obtain ⟨e, rfl⟩ := hf'.adj_iff.1 hz
  have hee : e ≠ e' := fun h1 => hzo (by rw [h1, he''])
  replace hle : l • e = e := hf'.injective_edge <| by
    rw [hf'.smul_edge, hff' l hle]
    exact (smul_eq_of_mem_half hS.isTree hS.smul_adj hz (self_mem_half _ _) hgz hlε hlg).2
  clear hf' he'' hff' hlε hgz hz hzo heg
  have hea : τ e ≠ a := fun h1 => hee ((he e).1 h1)
  by_cases heb : τ e = b
  · obtain ⟨f', ε', hf', he'', hff'⟩ := hmir e
    exact hS.exists_isSeifertVertex_of_smul_eq h hT hR hab.symm hV hK heb hf' he'' hff' hx hy hxy
      hl1 hl.2 hl.1 hle
  obtain ⟨d, had, hed⟩ := exists_mem_half hT.isTree hea
  obtain rfl := hleaf d had
  obtain ⟨c, hbc, hec⟩ := exists_mem_half hT.isTree heb
  have hca : c ≠ a := by
    rintro rfl
    exact notMem_half_symm hT.isTree hbc hed hec
  obtain ⟨q, hq, -⟩ := exists_mem_half hT.isTree (Ne.symm heb)
  have hlτ : l • τ e = τ e := h.region_injective hR.isTree hT.isTree <| by
    rw [h.region_smul hadjT hq, ← hS.region_eq (by rw [← hS.smul_edge, hle])]
  have h1 := (h.stabilizer_eq hbc).ge ⟨l, ⟨hl.2, (smul_eq_of_mem_half hT.isTree hadjT hbc
    (self_mem_half _ _) hec hl.2 hlτ).2⟩, rfl⟩
  have h2 := (h.stabilizer_eq hab.symm).ge ⟨l, hl.symm, rfl⟩
  obtain ⟨w, hw, hwa, hlw⟩ := h.exists_adj_smul_eq hR.isTree hadj hab.symm h2.1 (h.adj hbc)
    (h.region_side hbc) h1.1 h1.2 fun h3 h4 => hca (h.eq_of_side_eq hbc.symm hab h4 h3)
  exact UniversalPairing.exists_isSeifertVertex_of_smul_eq (hV _) hK hw (h.adj hab.symm) hwa
    ((map_ne_one_iff f hS.injective).2 hl1) h2.1 hlw h2.2

end Kinds

end IsSeamMap

end UniversalPairing
