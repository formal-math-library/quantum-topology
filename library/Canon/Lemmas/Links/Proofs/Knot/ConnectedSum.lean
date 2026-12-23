import Canon.Bridge.Proofs.Knot.ConnectedSum
import Canon.Bridge.Proofs.Knot.PrimeLink
import Canon.Lemmas.Knot.SumPosition
import Canon.Lemmas.Links.Proofs.Knot.LinkOperations

/-!
# Connected sums and prime links in two parametrisations

Connected sums of links of `ℝ³` are described in the library in two ways. In
`Knot.Link.IsConnectedSum` the two arcs that close the halves of a link cut by the plane `x = 0`
are halves of the unit circle of the plane `z = 0`; in `Canon.Link.IsConnectedSum` they are any
arcs of that plane. Up to isotopy this makes no difference, and the change of parameter `t ↦ 2πt`
carries one relation to the other. The same follows for knots and for prime links, except that
the empty link is prime for `Knot.Link.IsPrime` only.

## Main results

* `Published.Links.ConnectedSum.isConnectedSum_linkEquiv_iff`: the connected sums of links
  correspond.
* `Published.Links.ConnectedSum.isConnectedSum_knotEquiv_iff`: the connected sums of knots
  correspond.
* `Published.Links.ConnectedSum.isPrime_linkEquiv_iff`: the prime links with a component
  correspond.
* `Published.Links.ConnectedSum.isPrime_empty`: the notions of prime link differ on the empty link.
-/

noncomputable section

open scoped Manifold
open Real Set

namespace Published.Links.ConnectedSum

open Published.Links.Knot (linkEquiv)

variable {n₁ n₂ n : ℕ}
  {L₁ : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
  {L : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- If one component of `L₁` is a planar closure of a component of `L`, and the other components
of `L₁` are the other components of `L` on the side of that closure, then `L₁` is a planar closure
of `L`. -/
theorem isPlanarClosure_of_component {σ : ℝ} (i₁ : Fin n₁) (i : Fin n)
    (hc : Canon.Link.IsPlanarClosure σ (L₁.component i₁).toPeriodOne (L.component i).toPeriodOne)
    (h₁ : ∀ j, j ≠ i₁ → (∀ t, 0 < σ * (L₁ j t) 0) ∧ ∃ j', j' ≠ i ∧ L j' = L₁ j)
    (h : ∀ j', j' ≠ i → (∃ j, j ≠ i₁ ∧ L₁ j = L j') ∨ ∀ t, σ * (L j' t) 0 ≤ 0) :
    Canon.Link.IsPlanarClosure σ L₁.toPeriodOne L.toPeriodOne := by
  obtain ⟨hr, hd, hz, hm⟩ := hc
  rw [_root_.Knot.Link.image_toPeriodOne, _root_.Knot.Link.image_toPeriodOne] at hr
  refine ⟨?_, fun (j : Fin n₁) (j' : Fin n) s t e ht => ?_, fun (j : Fin n₁) s hs => ?_,
    fun (j : Fin n₁) => ?_⟩
  · rw [_root_.Knot.Link.image_toPeriodOne, _root_.Knot.Link.image_toPeriodOne]
    refine Subset.antisymm ?_ ?_
    · rintro p ⟨hp, hp0⟩
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      by_cases hj : j = i₁
      · subst hj
        obtain ⟨s, hs⟩ := mem_iUnion.1 (hr.le ⟨mem_iUnion.2 ⟨0, t, rfl⟩, hp0⟩).1
        exact ⟨mem_iUnion.2 ⟨i, hs⟩, hp0⟩
      · obtain ⟨-, j', -, e⟩ := h₁ j hj
        exact ⟨mem_iUnion.2 ⟨j', t, congrFun e t⟩, hp0⟩
    · rintro p ⟨hp, hp0⟩
      obtain ⟨j', t, rfl⟩ := mem_iUnion.1 hp
      by_cases hj' : j' = i
      · subst hj'
        obtain ⟨s, hs⟩ := mem_iUnion.1 (hr.ge ⟨mem_iUnion.2 ⟨0, t, rfl⟩, hp0⟩).1
        exact ⟨mem_iUnion.2 ⟨i₁, hs⟩, hp0⟩
      · obtain ⟨j, -, e⟩ | h' := h j' hj'
        · exact ⟨mem_iUnion.2 ⟨j, t, congrFun e t⟩, hp0⟩
        · exact absurd (h' t) (not_le.2 hp0)
  · by_cases hj' : j' = i
    · subst hj'
      by_cases hj : j = i₁
      · subst hj
        exact hd (0 : Fin 1) (0 : Fin 1) s t e ht
      · obtain ⟨-, k, hk, ek⟩ := h₁ j hj
        exact absurd (L.injective ((congrFun ek _).trans e)).1 hk
    · obtain ⟨k, -, ek⟩ | h' := h j' hj'
      · obtain ⟨rfl, m, hm⟩ := L₁.toPeriodOne.eq_imp j k s t (e.trans (congrFun ek _).symm)
        have hp : Function.Periodic (deriv (L₁.toPeriodOne.curve j)) 1 := fun u => by
          rw [← deriv_comp_add_const]
          exact congrArg (fun f => deriv f u) (funext (L₁.toPeriodOne.periodic j))
        refine ⟨1, one_pos, ?_⟩
        rw [one_smul, hm, show L.toPeriodOne.curve j' = L₁.toPeriodOne.curve j from
          funext fun u => (congrFun ek _).symm]
        simpa using (hp.int_mul m) s
      · exact absurd (h' _) (not_le.2 ht)
  · by_cases hj : j = i₁
    · subst hj
      exact hz (0 : Fin 1) s hs
    · exact absurd ((h₁ j hj).1 _) (not_lt.2 hs)
  · by_cases hj : j = i₁
    · subst hj
      exact hm (0 : Fin 1)
    · exact ⟨0, (h₁ j hj).1 _⟩

/-- A connected sum of links is one in period one. -/
theorem isConnectedSum_toPeriodOne (h : L₁.IsConnectedSum L₂ L) :
    Canon.Link.IsConnectedSum L₁.toPeriodOne L₂.toPeriodOne L.toPeriodOne := by
  obtain ⟨l₁, l₂, l, i₁, i₂, i, h₁, h₂, h, hpos, hl, hr, hall⟩ := h
  obtain ⟨hn, ht, hc₁, hc₂⟩ := _root_.Knot.isPlaneSum_of_isSumPosition (l₁.component i₁)
    (l₂.component i₂) (l.component i) hpos
  have hoff : ∀ j, j ≠ i → ∀ t, (l j t) 0 ≠ 0 := fun j hj t => by
    obtain ⟨k, hk, e⟩ | ⟨k, hk, e⟩ := hall j hj
    · exact e ▸ ((hl k hk).1 t).ne
    · exact e ▸ ((hr k hk).1 t).ne'
  refine ⟨l₁.toPeriodOne, l₂.toPeriodOne, l.toPeriodOne,
    _root_.Knot.Link.isIsotopic_toPeriodOne h₁.symm,
    _root_.Knot.Link.isIsotopic_toPeriodOne h₂.symm,
    _root_.Knot.Link.isIsotopic_toPeriodOne h.symm, ?_, fun (j : Fin n) s hs => ?_, ?_, ?_⟩
  · have hf : Function.Injective fun p : Fin 1 × ℝ => (i, p.2) := fun p q e =>
      Prod.ext (Subsingleton.elim _ _) (Prod.ext_iff.1 e).2
    refine (congrArg ncard ?_).trans ((ncard_image_of_injective _ hf).trans hn)
    ext ⟨j, t⟩
    constructor
    · rintro ⟨hI, h0⟩
      by_cases hj : j = i
      · subst hj
        exact ⟨(0, t), ⟨hI, h0⟩, rfl⟩
      · exact absurd h0 (hoff j hj _)
    · rintro ⟨q, hq, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      exact hq
  · by_cases hj : j = i
    · subst hj
      exact ht (0 : Fin 1) s hs
    · exact absurd hs (hoff j hj _)
  · refine isPlanarClosure_of_component i₁ i hc₁
      (fun j hj => ⟨fun t => by linarith [(hl j hj).1 t], (hl j hj).2⟩) fun j' hj' =>
      (hall j' hj').imp_right fun ⟨k, hk, e⟩ t => ?_
    have := (hr k hk).1 t
    rw [e] at this
    linarith
  · refine isPlanarClosure_of_component i₂ i hc₂
      (fun j hj => ⟨fun t => by linarith [(hr j hj).1 t], (hr j hj).2⟩) fun j' hj' =>
      (hall j' hj').symm.imp_right fun ⟨k, hk, e⟩ t => ?_
    have := (hl k hk).1 t
    rw [e] at this
    linarith

/-- A connected sum of links stays one when the components of the three links are renumbered and
some components of the sum are reversed, the summands being reversed along with the sum. -/
theorem exists_isConnectedSum_reindex_reorient (h : L₁.IsConnectedSum L₂ L)
    (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) (σ : Equiv.Perm (Fin n))
    (ε : Fin n → Bool) :
    ∃ (f₁ : Fin n₁ → Fin n) (f₂ : Fin n₂ → Fin n),
      ((L₁.reindex σ₁).reorient (ε ∘ f₁)).IsConnectedSum
        ((L₂.reindex σ₂).reorient (ε ∘ f₂)) ((L.reindex σ).reorient ε) := by
  obtain ⟨l₁, l₂, l, i₁, i₂, i, h₁, h₂, h, hpos, hl, hr, hall⟩ := h
  have hf : ∀ {m : ℕ} (k : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (a : Fin m),
      (∀ j, j ≠ a → ∃ j', j' ≠ i ∧ l j' = k j) →
        ∃ f : Fin m → Fin n, f a = i ∧ ∀ j, j ≠ a → f j ≠ i ∧ l (f j) = k j := by
    classical
    intro m k a hk
    choose f hf using hk
    exact ⟨fun j => if hj : j = a then i else f j hj, dif_pos rfl, fun j hj => by
      simpa only [dif_neg hj] using hf j hj⟩
  obtain ⟨f₁, hf₁, hf₁'⟩ := hf l₁ i₁ fun j hj => (hl j hj).2
  obtain ⟨f₂, hf₂, hf₂'⟩ := hf l₂ i₂ fun j hj => (hr j hj).2
  obtain ⟨θ, hθ⟩ : ∃ θ, _root_.Knot.IsSumPosition
      (fun t => _root_.Knot.rotX θ (l₁ i₁ (_root_.Knot.Link.flip (ε (σ.symm i)) t)))
      (fun t => _root_.Knot.rotX θ (l₂ i₂ (_root_.Knot.Link.flip (ε (σ.symm i)) t)))
      (fun t => _root_.Knot.rotX θ (l i (_root_.Knot.Link.flip (ε (σ.symm i)) t))) := by
    cases ε (σ.symm i)
    · exact ⟨0, by simpa [_root_.Knot.rotX_zero, _root_.Knot.Link.flip] using hpos⟩
    · exact ⟨π, hpos.reverse⟩
  let T : ∀ {m : ℕ}, _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m → Equiv.Perm (Fin m) →
      (Fin m → Fin n) → _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m := fun k τ f =>
    ((k.reindex τ).reorient (ε ∘ fun j => σ.symm (f (τ j)))).mapEquiv (_root_.Knot.rotX θ)
  have hT : ∀ {m : ℕ} {k K : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
      (τ : Equiv.Perm (Fin m)) (f : Fin m → Fin n), k.IsotopicB K →
        (T k τ f).IsotopicB ((K.reindex τ).reorient (ε ∘ fun j => σ.symm (f (τ j)))) :=
    fun τ f h => (_root_.Knot.Link.isotopic_mapEquiv_rotX _ θ).symm.trans
      ((h.reindex τ).reorient _)
  have e : ∀ {m : ℕ} (k : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
      (τ : Equiv.Perm (Fin m)) (f : Fin m → Fin n) (x : Fin m), T k τ f (τ.symm x) =
        fun t => _root_.Knot.rotX θ (k x (_root_.Knot.Link.flip (ε (σ.symm (f x))) t)) := by
    intro m k τ f x
    funext t
    change _root_.Knot.rotX θ (k (τ (τ.symm x))
      (_root_.Knot.Link.flip (ε (σ.symm (f (τ (τ.symm x))))) t)) = _
    rw [Equiv.apply_symm_apply]
  have hid : (ε ∘ fun j => σ.symm (id (σ j))) = ε := funext fun j => by simp
  refine ⟨fun j => σ.symm (f₁ (σ₁ j)), fun j => σ.symm (f₂ (σ₂ j)), T l₁ σ₁ f₁, T l₂ σ₂ f₂,
    T l σ id, σ₁.symm i₁, σ₂.symm i₂, σ.symm i, hT σ₁ f₁ h₁, hT σ₂ f₂ h₂, hid ▸ hT σ id h,
    ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [e, e, e, hf₁, hf₂]
    exact hθ
  · obtain ⟨x, rfl⟩ := σ₁.symm.surjective j
    have hx : x ≠ i₁ := fun h => hj (congrArg _ h)
    rw [e]
    exact ⟨fun t => (hl x hx).1 _, σ.symm (f₁ x), fun h => (hf₁' x hx).1 (σ.symm.injective h),
      by rw [e, (hf₁' x hx).2]; rfl⟩
  · obtain ⟨x, rfl⟩ := σ₂.symm.surjective j
    have hx : x ≠ i₂ := fun h => hj (congrArg _ h)
    rw [e]
    exact ⟨fun t => (hr x hx).1 _, σ.symm (f₂ x), fun h => (hf₂' x hx).1 (σ.symm.injective h),
      by rw [e, (hf₂' x hx).2]; rfl⟩
  · obtain ⟨y, rfl⟩ := σ.symm.surjective j
    refine (hall y fun h => hj (congrArg _ h)).imp ?_ ?_
    · rintro ⟨x, hx, hxy⟩
      refine ⟨σ₁.symm x, fun h => hx (σ₁.symm.injective h), ?_⟩
      rw [e, e, ← hxy, (l.injective (congrFun ((hf₁' x hx).2.trans hxy) 0)).1]
      rfl
    · rintro ⟨x, hx, hxy⟩
      refine ⟨σ₂.symm x, fun h => hx (σ₂.symm.injective h), ?_⟩
      rw [e, e, ← hxy, (l.injective (congrFun ((hf₂' x hx).2.trans hxy) 0)).1]
      rfl

/-- The connected sums `Canon.Link.IsConnectedSum` are the connected sums
`Knot.Link.IsConnectedSum`: a link is a connected sum of two links exactly when the links that
correspond to the three under the bijection `linkEquiv` are so related. -/
theorem isConnectedSum_linkEquiv_iff :
    Canon.Link.IsConnectedSum (linkEquiv ⟨n₁, L₁⟩) (linkEquiv ⟨n₂, L₂⟩) (linkEquiv ⟨n, L⟩) ↔
      L₁.IsConnectedSum L₂ L := by
  refine ⟨fun h => ?_, isConnectedSum_toPeriodOne⟩
  obtain ⟨m₁, m₂, l₁, l₂, l, h₁, h₂, h', hs⟩ :=
    _root_.Knot.Link.exists_isConnectedSum_of_toPeriodOne h
  obtain rfl : m₁ = n₁ := (Fin.equiv_iff_eq.1 ⟨h₁.choose⟩).symm
  obtain rfl : m₂ = n₂ := (Fin.equiv_iff_eq.1 ⟨h₂.choose⟩).symm
  obtain ⟨σ₁, h₁⟩ := _root_.Knot.Link.isIsotopic_toPeriodOne_iff_equivalent.1 h₁.symm
  obtain ⟨σ₂, h₂⟩ := _root_.Knot.Link.isIsotopic_toPeriodOne_iff_equivalent.1 h₂.symm
  obtain ⟨_, _, k₁, k₂, k, i₁, i₂, i, g₁, g₂, g, hk⟩ :=
    exists_isConnectedSum_reindex_reorient hs σ₁ σ₂ 1 fun _ => false
  exact ⟨k₁, k₂, k, i₁, i₂, i, g₁.trans h₁, g₂.trans h₂, g.trans h'.symm, hk⟩

/-- Knots `Knot.Link` of `ℝ³` of period `2π` are in bijection with knots `Canon.Knot` of period
one, by the change of parameter `t ↦ 2πt`. -/
def knotEquiv : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 ≃ Canon.Knot where
  toFun K := K.toPeriodOneKnot
  invFun K := _root_.Knot.Link.ofPeriodOne K.1 (finCongr K.2.symm)
  left_inv K := _root_.Knot.Link.ofPeriodOne_toPeriodOne K
  right_inv := by
    rintro ⟨K, hK⟩
    obtain ⟨m, c, _, _, _, _⟩ := K
    obtain rfl : m = 1 := hK
    refine Subtype.ext ((congrArg (fun e => (_root_.Knot.Link.ofPeriodOne _ e).toPeriodOne)
      ?_).trans (_root_.Knot.Link.toPeriodOne_ofPeriodOne _))
    exact finCongr_refl _

/-- The connected sums `Canon.Knot.IsConnectedSum` are the connected sums `Knot.IsConnectedSum`:
a knot is a connected sum of two knots exactly when the knots that correspond to the three under
the bijection `knotEquiv` are so related. -/
theorem isConnectedSum_knotEquiv_iff
    {K₁ K₂ K : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    Canon.Knot.IsConnectedSum (knotEquiv K₁) (knotEquiv K₂) (knotEquiv K) ↔
      _root_.Knot.IsConnectedSum K₁ K₂ K := by
  refine ⟨fun h => ?_, fun h => h.toPeriodOneKnot⟩
  obtain ⟨k₁, k₂, k, i₁, i₂, i, h₁, h₂, h, hs, -⟩ := isConnectedSum_linkEquiv_iff.1 h
  rw [Subsingleton.elim i₁ 0, Subsingleton.elim i₂ 0, Subsingleton.elim i 0] at hs
  exact ⟨k₁, k₂, k, h₁, h₂, h, hs⟩

/-- The prime links `Canon.Link.IsPrime` are the prime links `Knot.Link.IsPrime` with at least one
component: if the link `M` of `ℝ³` represents the link `L` of the sphere, then `M`, carried over by
the bijection `linkEquiv`, is prime exactly when `L` is prime and not empty. Every link of the
sphere is represented by such an `M` (`Knot.Link.exists_isotopic_toSphere`). -/
theorem isPrime_linkEquiv_iff
    {L : _root_.Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {M : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hM : M.toSphere.UnorientedEquivalent L) :
    Canon.Link.IsPrime (linkEquiv ⟨n, M⟩) ↔ n ≠ 0 ∧ L.IsPrime := by
  refine ⟨fun h => ⟨h.1, fun ⟨h1, h2, ht⟩ => h.2.1 ⟨?_, ?_⟩, fun n₁ n₂ L₁ L₂ l hl hs => ?_⟩,
    fun h => _root_.Knot.Link.isPrime_toPeriodOne h.1 h.2 hM⟩
  · exact _root_.Knot.Link.isUnlink_toPeriodOne_iff.2
      (_root_.Knot.Link.unorientedEquivalent_toSphere_iff.1 (hM.trans ht))
  · change n = 1 ∨ n = 2
    omega
  · obtain ⟨σ, ε, h'⟩ := _root_.Knot.Link.unorientedEquivalent_toSphere_iff.1 (hl.trans hM.symm)
    obtain ⟨f₁, f₂, k₁, k₂, k, i₁, i₂, i, g₁, g₂, g, hk⟩ :=
      exists_isConnectedSum_reindex_reorient hs 1 1 σ ε
    have key : ∀ {m : ℕ} (K : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
        (δ : Fin m → Bool), Canon.Link.IsUnknot ((K.reindex 1).reorient δ).toPeriodOne →
          m = 1 ∧ K.UnorientedEquivalent (_root_.Knot.trivialLink m) := by
      intro m K δ hK
      obtain rfl : m = 1 := Fin.equiv_iff_eq.1 ⟨hK.choose_spec.choose⟩
      exact ⟨rfl, (_root_.Knot.Link.unorientedEquivalent_reorient K δ).trans
        (_root_.Knot.Link.isUnlink_toPeriodOne_iff.1 hK)⟩
    exact (h.2.2 _ _ (isConnectedSum_toPeriodOne
      ⟨k₁, k₂, k, i₁, i₂, i, g₁, g₂, g.trans h', hk⟩)).imp (key L₁ _) (key L₂ _)

/-- The two notions of prime link differ on the empty link, which is prime in the sense of
`Knot.Link.IsPrime` and not in the sense of `Canon.Link.IsPrime`. -/
theorem isPrime_empty
    (L : _root_.Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (M : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    L.IsPrime ∧ ¬Canon.Link.IsPrime (linkEquiv ⟨0, M⟩) :=
  ⟨⟨fun h => absurd h.1 (by norm_num), fun _ _ _ _ _ _ ⟨_, _, _, _, _, i, _⟩ => i.elim0⟩,
    fun h => h.1 rfl⟩

end Published.Links.ConnectedSum
