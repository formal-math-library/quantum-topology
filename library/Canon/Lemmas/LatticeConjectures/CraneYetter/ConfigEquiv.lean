/-
The admissible configurations on a dual cellulation as families of splitting vectors.
-/
import Canon.Lemmas.FusionTheory.Vacuum
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraph

/-!
# The admissible configurations on a dual cellulation

At a tetrahedron with labels `l` on its faces a coupon state is a label `x` of the inner edge, a
splitting vector of `x` into the labels of the faces `3, 1` and one into those of the faces
`2, 0`. The lower vertex fuses the incoming pair, `3, 1` for a positive tetrahedron and `2, 0`
for a negative one, and the upper vertex splits into the outgoing pair. So the admissible
configurations on the dual cellulation are the labellings of the triangles with a coupon state at
every tetrahedron.

## Main definitions

* `LatticeConjectures.DualCellulation.Gluing.configEquiv`: the admissible configurations as
  labellings with coupon states.

## Main results

* `LatticeConjectures.DualCellulation.Gluing.localConfig_configEquiv`: the states of the
  vertices.
-/

namespace LatticeConjectures.DualCellulation

open CombinatorialMapB FusionTheory

universe u v w

/-- The two faces whose labels split at a vertex, first that of its first leg. -/
def statePair (pos s : Bool) : Fin 4 × Fin 4 :=
  bif pos ^^ s then (3, 1) else (2, 0)

/-- The pair at a vertex: its legs, in the order in which their labels are split there. -/
theorem statePair_eq : ∀ pos s, statePair pos s =
    (legFace pos s (bif s then 2 else 1), legFace pos s (bif s then 1 else 2)) := by
  decide

namespace Gluing

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q)

/-- The states of the coupons over a labelling of the triangles: at each tetrahedron a label and
splitting vectors into the labels of the faces `3, 1` and of the faces `2, 0`. -/
abbrev Coupons (T : FusionTheory M) (l : Tri → M) :=
  ∀ σ : Tet, Σ x, T.V (l (G.face σ 3)) (l (G.face σ 1)) x ×
    T.V (l (G.face σ 2)) (l (G.face σ 0)) x

variable {G}

/-- The state of a vertex of the dual cellulation. -/
def tetState {l : Tri → M} (k : G.Coupons T l) (v : Tet × Bool) : Σ a b c, T.V a b c :=
  bif G.pos v.1 ^^ v.2 then
    ⟨l (G.face v.1 3), l (G.face v.1 1), (k v.1).1, (k v.1).2.1⟩
  else ⟨l (G.face v.1 2), l (G.face v.1 0), (k v.1).1, (k v.1).2.2⟩

/-- The labels of the state of a vertex. -/
theorem tetState_labels {l : Tri → M} (k : G.Coupons T l) (σ : Tet) (s : Bool) :
    (tetState k (σ, s)).1 = l (G.face σ (statePair (G.pos σ) s).1) ∧
      (tetState k (σ, s)).2.1 = l (G.face σ (statePair (G.pos σ) s).2) ∧
      (tetState k (σ, s)).2.2.1 = (k σ).1 := by
  simp only [tetState, statePair]
  cases G.pos σ ^^ s <;> exact ⟨rfl, rfl, rfl⟩

variable [Fintype Tet] [DecidableEq Tet]

omit [DecidableEq Tet] in
/-- The root of a vertex of the dual cellulation is its end of the inner edge, which leaves at
the lower vertex. -/
theorem isRoot_dualDir_iff (d : (Tet × Bool) × Fin 3) :
    G.dualMap.IsRoot G.dualDir d ↔ d.2 = 0 := by
  obtain ⟨⟨σ, s⟩, k⟩ := d
  have hm : ∀ k, (G.dartEquiv ((σ, s), k)).2 = if k = 0 then !s else s := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp [G.dartEquiv_inner]
    · simp [G.dartEquiv_leg σ s hk, hk]
  have h1 : G.dualMap.rot ((σ, s), k) = ((σ, s), k + 1) := rfl
  have h2 : G.dualMap.rot ((σ, s), k + 1) = ((σ, s), k + 1 + 1) := rfl
  simp only [CombinatorialMapB.IsRoot, h1, h2, ne_eq, G.dualDir_eq_iff, hm]
  clear hm h1 h2
  revert k s
  decide

/-- The label that a state of a vertex gives to a dart there. -/
theorem stateLabel_dual (σ : Tet) (s : Bool) (x : Σ a b c, T.V a b c) :
    stateLabel G.dualMap G.dualDir x ((σ, s), 0) = x.2.2.1 ∧
      stateLabel G.dualMap G.dualDir x ((σ, s), bif s then 2 else 1) = x.1 ∧
      stateLabel G.dualMap G.dualDir x ((σ, s), bif s then 1 else 2) = x.2.1 := by
  have hr : ∀ k : Fin 3, G.dualMap.rot ((σ, s), k) = ((σ, s), k + 1) := fun _ => rfl
  have hd : ∀ k : Fin 3, k ≠ 0 →
      ((G.dualDir (G.dualMap.edge ((σ, s), k)) = ((σ, s), k)) ↔ s = true) := fun k hk => by
    rw [G.dualDir_eq_iff, G.dartEquiv_leg σ s hk]
  simp only [stateLabel, isRoot_dualDir_iff, hr]
  cases s <;> simp [hd]

/-- A state is that of a configuration at a vertex only with the labels of its edges. -/
theorem labels_of_localConfig_eq {c : (e : (Tet ⊕ Tri) ⊕ (Tet × Bool)) → T.SiteBasis G.dualMap e}
    {σ : Tet} {s : Bool} {x : Σ a b c, T.V a b c}
    (h : localConfig G.dualMap G.dualDir c (σ, s) = stateConfig G.dualMap G.dualDir (σ, s) x) :
    x.1 = T.dartLabel G.dualMap c (G.dualDir (.inr (G.face σ (statePair (G.pos σ) s).1))) ∧
      x.2.1 = T.dartLabel G.dualMap c (G.dualDir (.inr (G.face σ (statePair (G.pos σ) s).2))) ∧
      x.2.2.1 = T.dartLabel G.dualMap c (G.dualDir (.inl σ)) := by
  obtain ⟨h0, h1, h2⟩ := stateLabel_dual (G := G) σ s x
  have hl : ∀ k : Fin 3, stateLabel G.dualMap G.dualDir x ((σ, s), k) =
      T.dartLabel G.dualMap c (G.dualDir (G.dartEquiv ((σ, s), k)).1) := fun k =>
    (congrFun (congrArg (·.1) h) ⟨((σ, s), k), rfl⟩).symm
  rw [hl] at h0 h1 h2
  rw [G.dartEquiv_inner] at h0
  rw [G.dartEquiv_leg σ s (by cases s <;> decide)] at h1 h2
  simp only [statePair_eq]
  exact ⟨h1.symm, h2.symm, h0.symm⟩

/-- The configuration of a labelling with coupon states. -/
noncomputable def couponConfig {l : Tri → M} (k : G.Coupons T l) :
    (e : (Tet ⊕ Tri) ⊕ (Tet × Bool)) → T.SiteBasis G.dualMap e
  | .inl e => ⟨fun d => if d.1 = G.dualDir e then Sum.elim (fun σ => (k σ).1) l e
      else T.dual (Sum.elim (fun σ => (k σ).1) l e), by
    rintro ⟨d, hd⟩
    have hb := G.dualDir_isBranching
    subst hd
    by_cases ho : G.dualDir (G.dualMap.edge d) = d
    · simp [ho, G.dualMap.flip_ne]
    · simp [hb.dir_edge_eq_flip ho, (G.dualMap.flip_ne d).symm, T.dual_dual]⟩
  | .inr v => stateSite (tetState k v)

/-- The edge of a labelling with coupon states, read along its orientation. -/
theorem dartLabel_couponConfig {l : Tri → M} (k : G.Coupons T l) (e : Tet ⊕ Tri) :
    T.dartLabel G.dualMap (couponConfig k) (G.dualDir e) = Sum.elim (fun σ => (k σ).1) l e := by
  have key : ∀ e' (h : G.dualMap.edge (G.dualDir e) = e'), e' = e →
      ((couponConfig k (.inl e')).1 ⟨G.dualDir e, h⟩) = Sum.elim (fun σ => (k σ).1) l e := by
    rintro e' h rfl
    simp [couponConfig]
  exact key _ rfl (G.dualDir_isBranching.1 e)

/-- The configuration of coupon states has these states at the vertices. -/
theorem localConfig_couponConfig {l : Tri → M} (k : G.Coupons T l) (v : Tet × Bool) :
    localConfig G.dualMap G.dualDir (couponConfig k) v =
      stateConfig G.dualMap G.dualDir v (tetState k v) := by
  obtain ⟨σ, s⟩ := v
  refine Prod.ext (funext fun ⟨⟨⟨σ', s'⟩, j⟩, hd⟩ => ?_) rfl
  obtain ⟨rfl, rfl⟩ : σ' = σ ∧ s' = s := Prod.mk.inj hd
  obtain ⟨h0, h1, h2⟩ := stateLabel_dual (G := G) σ' s' (tetState k (σ', s'))
  obtain ⟨t0, t1, t2⟩ := tetState_labels k σ' s'
  rw [statePair_eq] at t0 t1
  change T.dartLabel G.dualMap (couponConfig k) (G.dualDir (G.dartEquiv ((σ', s'), j)).1) =
    stateLabel G.dualMap G.dualDir (tetState k (σ', s')) ((σ', s'), j)
  rw [dartLabel_couponConfig]
  have hj : ∀ (s : Bool) (j : Fin 3),
      j = 0 ∨ j = (bif s then 2 else 1) ∨ j = (bif s then 1 else 2) := by decide
  rcases hj s' j with rfl | rfl | rfl
  · rw [G.dartEquiv_inner, h0, t2, Sum.elim_inl]
  · rw [G.dartEquiv_leg σ' s' (by cases s' <;> decide), h1, t0, Sum.elim_inr]
  · rw [G.dartEquiv_leg σ' s' (by cases s' <;> decide), h2, t1, Sum.elim_inr]

/-- Coupon states and labels are determined by their configuration. -/
theorem couponConfig_injective :
    Function.Injective fun p : Σ l, G.Coupons T l => couponConfig p.2 := by
  rintro ⟨l, k⟩ ⟨l', k'⟩ h
  dsimp only at h
  obtain rfl : l = l' := funext fun t => by
    rw [show l t = _ from (dartLabel_couponConfig k (.inr t)).symm, h, dartLabel_couponConfig]
    rfl
  refine Sigma.ext rfl (heq_of_eq (funext fun σ => ?_))
  have hs : ∀ s, tetState k (σ, s) = tetState k' (σ, s) := fun s =>
    stateConfig_injective G.dualDir_isBranching G.dualMap_isTrivalent (σ, s)
      (by rw [← localConfig_couponConfig, ← localConfig_couponConfig, h])
  change k σ = k' σ
  have h1 := hs !G.pos σ
  have h2 := hs (G.pos σ)
  simp only [tetState, Bool.bne_not_self, cond_true] at h1
  simp only [tetState, bne_self_eq_false, cond_false] at h2
  revert h1 h2
  rcases k σ with ⟨x, φ, ψ⟩
  rcases k' σ with ⟨x', φ', ψ'⟩
  intro h1 h2
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h1 h2
  obtain ⟨rfl, h1⟩ := h1
  simp only [heq_eq_eq, true_and] at h1 h2
  subst h1 h2
  rfl

/-- Every admissible configuration has coupon states. -/
theorem exists_couponConfig_eq
    {c : (e : (Tet ⊕ Tri) ⊕ (Tet × Bool)) → T.SiteBasis G.dualMap e}
    (hc : ∀ v, T.IsAdmissibleAt G.dualMap G.dualDir c v) :
    ∃ p : Σ l, G.Coupons T l, couponConfig p.2 = c := by
  have hb := G.dualDir_isBranching
  have hΓ := G.dualMap_isTrivalent
  choose x hx using fun v => (isAdmissibleAt_iff_exists_stateConfig hb hΓ c v).1 (hc v)
  let l : Tri → M := fun t => T.dartLabel G.dualMap c (G.dualDir (.inr t))
  have key : ∀ σ s a b e,
      l (G.face σ (statePair (G.pos σ) s).1) = a → l (G.face σ (statePair (G.pos σ) s).2) = b →
      T.dartLabel G.dualMap c (G.dualDir (.inl σ)) = e →
      ∃ φ : T.V a b e, x (σ, s) = ⟨a, b, e, φ⟩ := by
    intro σ s a b e ha hb' he
    obtain ⟨e1, e2, e3⟩ := labels_of_localConfig_eq (hx (σ, s))
    revert e1 e2 e3
    obtain ⟨a', b', e', φ⟩ := x (σ, s)
    rintro rfl rfl rfl
    subst ha hb' he
    exact ⟨φ, rfl⟩
  choose φ hφ using fun σ => key σ (!G.pos σ) (l (G.face σ 3)) (l (G.face σ 1)) _
    (by simp [statePair]) (by simp [statePair]) rfl
  choose ψ hψ using fun σ => key σ (G.pos σ) (l (G.face σ 2)) (l (G.face σ 0)) _
    (by simp [statePair]) (by simp [statePair]) rfl
  refine ⟨⟨l, fun σ => ⟨_, φ σ, ψ σ⟩⟩, localConfig_injective hb (funext fun v => ?_)⟩
  dsimp only
  rw [localConfig_couponConfig, hx v]
  congr 1
  obtain ⟨σ, s⟩ := v
  rcases Bool.eq_or_eq_not s (G.pos σ) with rfl | rfl
  · simp [tetState, hψ σ]
  · simp [tetState, hφ σ]

variable (G T) in
/-- **The admissible configurations on the dual cellulation** are the labellings of the triangles
with a coupon state at every tetrahedron. -/
noncomputable def configEquiv : (Σ l, G.Coupons T l) ≃
    {c : (e : (Tet ⊕ Tri) ⊕ (Tet × Bool)) → T.SiteBasis G.dualMap e //
      ∀ v, T.IsAdmissibleAt G.dualMap G.dualDir c v} :=
  Equiv.ofBijective
    (fun p => ⟨couponConfig p.2, fun v => (isAdmissibleAt_iff_exists_stateConfig
      G.dualDir_isBranching G.dualMap_isTrivalent _ v).2 ⟨_, localConfig_couponConfig p.2 v⟩⟩)
    ⟨fun _ _ h => couponConfig_injective (congrArg Subtype.val h), fun c =>
      (exists_couponConfig_eq c.2).imp fun _ h => Subtype.ext h⟩

/-- The states of the vertices. -/
@[simp]
theorem localConfig_configEquiv (p : Σ l, G.Coupons T l) (v : Tet × Bool) :
    localConfig G.dualMap G.dualDir (configEquiv T G p).1 v =
      stateConfig G.dualMap G.dualDir v (tetState p.2 v) :=
  localConfig_couponConfig p.2 v

end Gluing

end LatticeConjectures.DualCellulation
