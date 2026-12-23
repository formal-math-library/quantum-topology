import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Annuli
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.GoodExchange
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.HandleSheet
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.RootCover
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft

/-!
# Sheets with handles in a double cover

The tube of a sheet with handles is simply connected, so two tubes in a double cover lie over it,
one for each square root.  A map that is lifted to the cover has there two sheets with the same
handles, and the parities of their circles are the same.

## Main definitions

* `HandleCalculus.Gompf.RootCover.IsRoot`: a continuous square root over a tube.
* `HandleCalculus.Gompf.RootCover.IsRoot.tube`: the tube in the cover.

## Main results

* `HandleCalculus.Gompf.RootCover.exists_isRoot`: existence of roots.
* `HandleCalculus.Gompf.RootCover.IsRoot.range_union_range_neg`: the two tubes over a tube.
* `HandleCalculus.Gompf.RootCover.Lift.exists_isHandleSheet`: **the sheets in the cover**.
* `HandleCalculus.Gompf.tubeParity_comp`: local diffeomorphisms keep parities.
-/

open Set Function Filter Topology
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M Z : ClosedFour}

/-- **Local diffeomorphisms keep the parity of a tube** about a circle which is contractible in an
open set where they are defined, if no turn bounds. -/
theorem tubeParity_comp [ConnectedSpace Z.carrier] [ConnectedSpace M.carrier] {z : Z.carrier}
    (hz : ¬TurnBounds univ z) {m : M.carrier} (hm : ¬TurnBounds univ m) {O : Set Z.carrier}
    (hO : IsOpen O) {k : Z.carrier → M.carrier}
    (hk : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ k x ∧
      Z.orientation.PreservesAt M.orientation k x) {T : CircleModel → Z.carrier}
    (hT : ∀ θ, IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T (0, θ))
    (hp : ∀ θ, modelOrientation.PreservesAt Z.orientation T (0, θ))
    (hi : Injective fun θ => k (T (0, θ))) {γ : C(Circle, O)}
    (hγ : ∀ θ, (γ θ : Z.carrier) = T (0, θ)) (hn : γ.Nullhomotopic) :
    tubeParity (k ∘ T) = tubeParity T := by
  have hk' : ∀ θ, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ k (T (0, θ)) ∧
      Z.orientation.PreservesAt M.orientation k (T (0, θ)) := fun θ => hk _ (hγ θ ▸ (γ θ).2)
  obtain ⟨r, ⟨h1, h2⟩, hr⟩ := (((eventually_isCircleTube hT hp (hi.of_comp (f := k))).and
    (eventually_isCircleTube (T := k ∘ T) (fun θ => (hT θ).comp _ _ (hk' θ).1)
      (fun θ => (hk' θ).2.comp (hp θ) ((hk' θ).1.mdifferentiableAt (by simp))
        ((hT θ).mdifferentiableAt (by simp))) hi)).and self_mem_nhdsWithin).exists
  have h3 := h1.isGoodNull_comp_iff hz hm h2 hO hk γ (fun θ => (hγ θ).trans (by
    simp [thinCircle, squash_zero])) hn
  have h4 : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  exact h4 _ _ ((tubeParity_eq_zero_iff hr h2).trans (h3.trans (tubeParity_eq_zero_iff hr h1).symm))

namespace RootCover

variable {c : RootCover M Z} {ψ : CellModel 2 2 → M.carrier} {r : C(CellModel 2 2, Circle)}

variable (c ψ r) in
/-- The map `r` is a square root of the value of the cover over the tube `ψ`. -/
def IsRoot : Prop :=
  ∀ p, ψ p ∈ c.base ∧ r p ^ 2 = c.value (ψ p)

/-- **Existence of roots** over a tube, which is simply connected. -/
theorem exists_isRoot (hψ : Continuous ψ) (hc : ∀ p, ψ p ∈ c.base) : ∃ r, c.IsRoot ψ r := by
  obtain ⟨θ, -, hθ⟩ := (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun p => c.value (ψ p), c.continuousOn_value.comp_continuous hψ hc⟩ (0 : CellModel 2 2)
    (Complex.arg (c.value (ψ 0))) (Circle.exp_arg _)).exists
  refine ⟨⟨fun p => Circle.exp (θ p / 2), by fun_prop⟩, fun p => ⟨hc p, ?_⟩⟩
  show Circle.exp (θ p / 2) ^ 2 = _
  rw [sq, ← Circle.exp_add, add_halves]
  exact congrFun hθ p

namespace IsRoot

/-- The other root. -/
theorem neg (hr : c.IsRoot ψ r) : c.IsRoot ψ (-r) := fun p =>
  ⟨(hr p).1, (neg_sq (r p)).trans (hr p).2⟩

/-- The tube in the cover given by a root. -/
def tube (hr : c.IsRoot ψ r) (p : CellModel 2 2) : Z.carrier :=
  c.incl ⟨(ψ p, r p), hr p⟩

variable (hr : c.IsRoot ψ r)

/-- The tube lies over the given one. -/
theorem proj_tube (p : CellModel 2 2) : c.proj (hr.tube p) = ψ p :=
  c.proj_incl _

/-- **The tube in the cover** is a tube. -/
theorem isOpenEmbedding_tube (hψ : IsOpenEmbedding ψ) : IsOpenEmbedding hr.tube := by
  have h1 : Continuous hr.tube := c.isOpenEmbedding_incl.continuous.comp
    ((hψ.continuous.prodMk r.continuous).subtype_mk _)
  have h2 : c.proj ∘ hr.tube = ψ := funext hr.proj_tube
  have h3 : IsLocalHomeomorph hr.tube := isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 <|
    .of_comp_left (g := c.proj) (h2.symm ▸ hψ.isLocalHomeomorph.isLocalHomeomorphOn)
      (IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := 𝓡∂ 4) (J := 𝓡∂ 4) (n := ∞) fun x => by
        obtain ⟨_, p, -, rfl⟩ := x
        exact c.isLocalDiffeomorphAt_proj _) fun x _ => h1.continuousAt
  exact h3.isOpenEmbedding_of_injective fun p q h => hψ.injective <|
    (hr.proj_tube p).symm.trans ((congrArg c.proj h).trans (hr.proj_tube q))

/-- The tube meets the part over a set where the given tube meets the set. -/
theorem tube_mem_liftSet {A : Set M.carrier} {p : CellModel 2 2} :
    hr.tube p ∈ c.liftSet A ↔ ψ p ∈ A :=
  c.incl_mem_liftSet

/-- **The two tubes** are the whole part of the cover over the given tube. -/
theorem range_union_range_neg : range hr.tube ∪ range hr.neg.tube = c.liftSet (range ψ) := by
  refine Subset.antisymm (union_subset ?_ ?_) ?_
  · rintro _ ⟨p, rfl⟩
    exact hr.tube_mem_liftSet.2 ⟨p, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact hr.neg.tube_mem_liftSet.2 ⟨p, rfl⟩
  · rintro _ ⟨⟨⟨x, w⟩, hx, hw⟩, ⟨p, rfl : ψ p = x⟩, rfl⟩
    have h1 : (w : ℂ) ^ 2 = (r p : ℂ) ^ 2 := by
      exact_mod_cast congrArg (Subtype.val : Circle → ℂ) (hw.trans (hr p).2.symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
    · exact .inl ⟨p, congrArg c.incl (Subtype.ext (Prod.ext rfl (Subtype.ext h.symm)))⟩
    · exact .inr ⟨p, congrArg c.incl (Subtype.ext (Prod.ext rfl (Subtype.ext h.symm)))⟩

/-- The two tubes are disjoint. -/
theorem disjoint_range_neg (hψ : Injective ψ) : Disjoint (range hr.tube) (range hr.neg.tube) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, h⟩
  have h1 := congrArg Subtype.val (c.isOpenEmbedding_incl.injective h)
  obtain rfl : q = p := hψ (congrArg Prod.fst h1)
  exact Circle.neg_ne_self _ (congrArg Prod.snd h1)

end IsRoot

namespace Lift

variable {Y : Type} [TopologicalSpace Y] {F : C(M.carrier, Y)} {h : M.carrier ≃ₜ Y} {W : Set Y}
  {φ : CellModel 2 2 → Y} {g : ℕ} {e : Fin g → HandleModel → M.carrier}

/-- The points over which a point of the cover lies in the image of the lifted map. -/
theorem mem_base (L : c.Lift fun x => h.symm (F x)) (hF : ∀ x ∉ c.base, F x = h x) {x : M.carrier}
    {q : {q : M.carrier × Circle // q.1 ∈ c.base ∧ q.2 ^ 2 = c.value q.1}} (hx : F x = h q.1.1) :
    x ∈ c.base ∧ ((L.factor x)⁻¹ * q.1.2) ^ 2 = c.value x := by
  have h1 : x ∈ c.base := by
    by_contra h1
    exact h1 (h.injective ((hF x h1).symm.trans hx) ▸ q.2.1)
  have h2 : Circle.exp (Complex.arg (c.value x) / 2) ^ 2 = c.value x := by
    rw [sq, ← Circle.exp_add, add_halves, Circle.exp_arg]
  obtain ⟨h3, -⟩ := L.map_incl ⟨(x, _), h1, h2⟩
  have h4 : q.1.2 ^ 2 = L.factor x ^ 2 * c.value x := by
    rw [q.2.2, ← h.symm_apply_apply q.1.1, ← hx]
    exact h3.2.symm.trans ((mul_pow _ _ _).trans (congrArg (_ * ·) h2))
  exact ⟨h1, by rw [mul_pow, h4, inv_pow, inv_mul_cancel_left]⟩

/-- **The preimages of a point of the cover** under the lifted map. -/
theorem map_eq_incl_iff (L : c.Lift fun x => h.symm (F x)) (hF : ∀ x ∉ c.base, F x = h x)
    {z : Z.carrier} {q : {q : M.carrier × Circle // q.1 ∈ c.base ∧ q.2 ^ 2 = c.value q.1}} :
    L.map z = c.incl q ↔ ∃ x, ∃ hx : F x = h q.1.1,
      z = c.incl ⟨(x, (L.factor x)⁻¹ * q.1.2), L.mem_base hF hx⟩ := by
  constructor
  · intro hz
    have h1 : z ∈ range c.incl := by
      by_contra h1
      exact h1 ⟨q, hz.symm.trans (L.map_eq z h1)⟩
    obtain ⟨⟨⟨x, w⟩, hw⟩, rfl⟩ := h1
    obtain ⟨h2, h3⟩ := L.map_incl ⟨(x, w), hw⟩
    obtain rfl := c.isOpenEmbedding_incl.injective (h3.symm.trans hz)
    exact ⟨x, (h.apply_symm_apply _).symm, congrArg c.incl (Subtype.ext (Prod.ext rfl
      (inv_mul_cancel_left _ _).symm))⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := L.map_incl ⟨(x, (L.factor x)⁻¹ * q.1.2), L.mem_base hF hx⟩
    exact h2.trans (congrArg c.incl (Subtype.ext (Prod.ext
      ((congrArg h.symm hx).trans (h.symm_apply_apply _)) (mul_inv_cancel_left _ _))))

/-- **The sheets in the cover.**  Over a tube with a root, the lifted map has a sheet with the same
handles. -/
theorem exists_isHandleSheet (L : c.Lift fun x => h.symm (F x)) (hF : ∀ x ∉ c.base, F x = h x)
    (hs : IsHandleSheet F W φ e) (hr : c.IsRoot (h.symm ∘ φ) r) :
    ∃ e' : Fin g → HandleModel → Z.carrier, IsHandleSheet L.map (c.liftSet (h ⁻¹' W)) hr.tube e' ∧
      ∀ i q p, F (e i q) = φ p →
        ∃ h, e' i q = c.incl ⟨(e i q, (L.factor (e i q))⁻¹ * r p), h⟩ := by
  classical
  have hb : ∀ x p, F x = φ p → x ∈ c.base ∧ ((L.factor x)⁻¹ * r p) ^ 2 = c.value x :=
    fun x p hx => L.mem_base hF (q := ⟨(h.symm (φ p), r p), hr p⟩)
      (hx.trans (h.apply_symm_apply _).symm)
  let E := hs.isOpenEmbedding.isEmbedding.toHomeomorph
  have hE : ∀ y : range φ, φ (E.symm y) = y := fun y => congrArg Subtype.val (E.apply_symm_apply y)
  let s : ↥(F ⁻¹' range φ) → Z.carrier := fun x =>
    c.incl ⟨(x, (L.factor x)⁻¹ * r (E.symm ⟨F x, x.2⟩)), hb x _ (hE ⟨F x, x.2⟩).symm⟩
  have hsc : Continuous s := by
    refine c.isOpenEmbedding_incl.continuous.comp
      (.subtype_mk (.prodMk (by fun_prop) (.mul ?_ ?_)) _)
    · exact (L.continuousOn_factor.comp_continuous continuous_subtype_val fun x =>
        (hb x _ (hE ⟨F x, x.2⟩).symm).1).inv
    · exact r.continuous.comp (E.symm.continuous.comp
        ((F.continuous.comp continuous_subtype_val).subtype_mk _))
  let σ : M.carrier → Z.carrier := fun x => if hx : x ∈ F ⁻¹' range φ then s ⟨x, hx⟩ else hr.tube 0
  have hσs : ∀ x : F ⁻¹' range φ, s x = σ x := fun x => by simp only [σ, dif_pos x.2]
  have hσ : ∀ x p, F x = φ p → ∃ h, σ x = c.incl ⟨(x, (L.factor x)⁻¹ * r p), h⟩ := fun x p hx =>
    ⟨hb x p hx, (hσs ⟨x, p, hx.symm⟩).symm.trans (congrArg c.incl (Subtype.ext (Prod.ext rfl
      (congrArg (_ * r ·) (hs.isOpenEmbedding.injective ((hE ⟨F x, p, hx.symm⟩).trans hx))))))⟩
  have hσp : ∀ x, F x ∈ range φ → c.proj (σ x) = x := fun x ⟨p, hp⟩ => by
    obtain ⟨h1, h2⟩ := hσ x p hp.symm
    rw [h2, c.proj_incl]
  have hU : IsOpen (F ⁻¹' range φ) := hs.isOpenEmbedding.isOpen_range.preimage F.continuous
  have hσc : ∀ x, F x ∈ range φ → ContinuousAt σ x := fun x hx => by
    refine (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hx⟩)).1 ?_
    exact (hsc.congr hσs).continuousAt
  have hσi : ∀ x, F x ∈ range φ → c.proj ∘ σ =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [hU.mem_nhds hx] with y hy using hσp y hy
  have hσl : ∀ x, F x ∈ range φ → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ c.proj (σ x) ∧
      Z.orientation.PreservesAt M.orientation c.proj (σ x) := fun x ⟨p, hp⟩ => by
    obtain ⟨h1, h2⟩ := hσ x p hp.symm
    exact h2 ▸ ⟨c.isLocalDiffeomorphAt_proj _, c.preservesAt_proj _⟩
  have hσd : ∀ x, F x ∈ range φ → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ σ x := fun x hx =>
    (hσl x hx).1.of_comp_left (hσc x hx) (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Diffeomorph.refl (𝓡∂ 4) M.carrier ∞).isLocalDiffeomorph x) (hσi x hx).symm)
  have hσm : ∀ x p, F x = φ p → L.map (σ x) = hr.tube p := fun x p hx => by
    obtain ⟨h1, h2⟩ := hσ x p hx
    exact (L.map_eq_incl_iff hF (q := ⟨(h.symm (φ p), r p), hr p⟩)).2
      ⟨x, hx.trans (h.apply_symm_apply _).symm, h2⟩
  have hφ := hr.isOpenEmbedding_tube (h.symm.isOpenEmbedding.comp hs.isOpenEmbedding)
  refine ⟨fun i => σ ∘ e i, hs.comp hφ (fun p => ?_) hσd (fun x hx => ?_)
    ⟨?_, fun x hx y hy hxy => ?_, ?_⟩ hσm, fun i q => hσ (e i q)⟩
  · rw [hr.tube_mem_liftSet, ← hs.mem_iff p, mem_preimage, comp_apply, h.apply_symm_apply]
  · exact .of_comp_left (hσl x hx).2 ((M.orientation.preservesAt_id x).congr_of_eventuallyEq
      (hσi x hx).symm) ((hσl x hx).1.mdifferentiableAt (by simp))
      ((hσd x hx).mdifferentiableAt (by simp))
  · rintro x ⟨p, hp⟩
    exact ⟨p, (hσm x p hp.symm).symm⟩
  · rw [← hσp x hx, hxy, hσp y hy]
  · rintro z ⟨p, hp⟩
    obtain ⟨x, hx, hz⟩ :=
      (L.map_eq_incl_iff hF (q := ⟨(h.symm (φ p), r p), hr p⟩)).1 hp.symm
    have hx' : F x = φ p := hx.trans (h.apply_symm_apply _)
    obtain ⟨h6, h7⟩ := hσ x p hx'
    exact ⟨x, ⟨p, hx'.symm⟩, h7.trans hz.symm⟩

/-- **The deck transformation** exchanges the handles of the two sheets. -/
theorem deck_eq {L : c.Lift fun x => h.symm (F x)} {r₁ r₂ : C(CellModel 2 2, Circle)}
    {e₁ e₂ : Fin g → HandleModel → Z.carrier}
    (h₁ : ∀ i q p, F (e i q) = φ p →
      ∃ h, e₁ i q = c.incl ⟨(e i q, (L.factor (e i q))⁻¹ * r₁ p), h⟩)
    (h₂ : ∀ i q p, F (e i q) = φ p →
      ∃ h, e₂ i q = c.incl ⟨(e i q, (L.factor (e i q))⁻¹ * r₂ p), h⟩)
    (hr : ∀ p, r₂ p = -r₁ p) {i : Fin g} {q : HandleModel} {p : CellModel 2 2}
    (hq : F (e i q) = φ p) {A : Set M.carrier} (hA : e₁ i q ∈ c.liftSet A) :
    (c.deck A ⟨e₁ i q, hA⟩ : Z.carrier) = e₂ i q := by
  obtain ⟨h3, h4⟩ := h₁ i q p hq
  obtain ⟨h5, h6⟩ := h₂ i q p hq
  have h7 := c.isOpenEmbedding_incl.injective ((c.incl_coords A ⟨e₁ i q, hA⟩).trans h4)
  refine Eq.trans (congrArg c.incl (Subtype.ext (Prod.ext ?_ ?_))) h6.symm
  · exact congrArg (fun x => x.1.1) h7
  · refine (congrArg (fun x => -x.1.2) h7).trans ((mul_neg _ _).symm.trans ?_)
    exact congrArg (_ * ·) (hr p).symm

/-- The curves of a sheet are contractible in the cover. -/
theorem nullhomotopic {f : M.carrier → M.carrier} (L : c.Lift f) (hr : c.IsRoot ψ r)
    (hψ : IsOpenEmbedding ψ) {γ : C(Circle, range c.incl)}
    (hγ : ∀ θ, L.map (γ θ) ∈ range hr.tube) : γ.Nullhomotopic := by
  obtain ⟨F, h0, h1, hF, hF'⟩ := L.exists_homotopy
  have hi : ∀ t, ∀ z ∈ range c.incl, F (t, z) ∈ range c.incl := fun t z hz => by
    by_cases h : z ∈ c.liftSet L.support
    · exact image_subset_range _ _ (hF' t z h)
    · rwa [hF t z h]
  let E := (hr.isOpenEmbedding_tube hψ).isEmbedding.toHomeomorph
  let δ : C(Circle, CellModel 2 2) := ⟨fun θ => E.symm ⟨L.map (γ θ), hγ θ⟩, by fun_prop⟩
  let τ : C(CellModel 2 2, range c.incl) := ⟨fun p => ⟨hr.tube p, mem_range_self _⟩,
    (hr.isOpenEmbedding_tube hψ).continuous.subtype_mk _⟩
  have h2 : γ.Homotopic (τ.comp δ) := ⟨⟨⟨fun p => ⟨F (p.1, γ p.2), hi _ _ (γ p.2).2⟩, by fun_prop⟩,
    fun θ => Subtype.ext (h0 _), fun θ => Subtype.ext ((h1 _).trans
      (congrArg Subtype.val (E.apply_symm_apply ⟨L.map (γ θ), hγ θ⟩)).symm)⟩⟩
  obtain ⟨y, hy⟩ := ((id_nullhomotopic (CellModel 2 2)).comp_left δ).comp_right τ
  exact ⟨y, h2.trans hy⟩

section Parity

variable [ConnectedSpace Z.carrier] [ConnectedSpace M.carrier] {z : Z.carrier}
  (hz : ¬TurnBounds univ z) {m : M.carrier} (hm : ¬TurnBounds univ m)
  (L : c.Lift fun x => h.symm (F x)) (hs : IsHandleSheet F W φ e) {hr : c.IsRoot (h.symm ∘ φ) r}
  {e' : Fin g → HandleModel → Z.carrier}
  (hs' : IsHandleSheet L.map (c.liftSet (h ⁻¹' W)) hr.tube e')
  (he : ∀ i q p, F (e i q) = φ p → ∃ h, e' i q = c.incl ⟨(e i q, (L.factor (e i q))⁻¹ * r p), h⟩)
include hz hm hs hs' he

private theorem tubeParity_comp_eq (i : Fin g) {T : CircleModel → HandleModel}
    (hT : IsPositive modelOrientation handleOrientation T) {κ : Circle → Circle × Circle}
    (hκ : ∀ θ, T (0, θ) = (κ θ, 0)) (hw : ∀ θ, κ θ ∈ wedge) (hi : Injective κ) :
    tubeParity (e' i ∘ T) = tubeParity (e i ∘ T) := by
  obtain ⟨δ, hδ, h1⟩ := hs.exists_normal
  obtain ⟨δ', hδ', h2⟩ := hs'.exists_normal
  have h3 : ∀ θ, ∀ᶠ q in 𝓝 ((0, θ) : CircleModel), ∃ h, e' i (T q) = c.incl h ∧ h.1.1 = e i (T q) :=
    fun θ => by
      have h4 : ContinuousAt T (0, θ) := (hT.1 _).contMDiffAt.continuousAt
      filter_upwards [h4.eventually (hκ θ ▸ h1 i _ (hw θ))] with q ⟨x, hx⟩
      obtain ⟨h5, h6⟩ := he i _ _ hx
      exact ⟨_, h6, rfl⟩
  have h4 : ∀ θ, c.proj ∘ e' i ∘ T =ᶠ[𝓝 (0, θ)] e i ∘ T := fun θ => by
    filter_upwards [h3 θ] with q ⟨x, hx, hxq⟩
    exact (congrArg c.proj hx).trans ((c.proj_incl x).trans hxq)
  have h5 : ∀ θ, e' i (T (0, θ)) ∈ range c.incl := fun θ => by
    obtain ⟨x, hx, -⟩ := (h3 θ).self_of_nhds
    exact ⟨x, hx.symm⟩
  have hd : ∀ θ, IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ (e' i ∘ T) (0, θ) := fun θ =>
    (hT.1 _).comp _ _ (hκ θ ▸ hs'.isLocalDiffeomorphAt i _ (hw θ))
  have hd' : ∀ θ, IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ (e i ∘ T) (0, θ) := fun θ =>
    (hT.1 _).comp _ _ (hκ θ ▸ hs.isLocalDiffeomorphAt i _ (hw θ))
  have hi' : Injective fun θ => (e i ∘ T) (0, θ) := fun θ θ' hθ =>
    hi (hs.injOn i (hw θ) (hw θ') (by simpa [hκ] using hθ))
  have hγ : Continuous fun θ => e' i (T (0, θ)) := continuous_iff_continuousAt.2 fun θ =>
    (hd θ).contMDiffAt.continuousAt.comp (f := fun θ => ((0, θ) : CircleModel)) (by fun_prop)
  refine (tubeParity_comp hz hm c.isOpenEmbedding_incl.isOpen_range ?_ hd (fun θ => ?_) ?_
    (γ := ⟨fun θ => ⟨e' i (T (0, θ)), h5 θ⟩, hγ.subtype_mk _⟩) (fun _ => rfl)
    (L.nullhomotopic hr (h.symm.isOpenEmbedding.comp hs.isOpenEmbedding) fun θ => ?_)).symm.trans
    (tubeParity_congr (eventually_isCircleTube hd' (fun θ => ?_) hi') h4)
  · rintro _ ⟨q, rfl⟩
    exact ⟨c.isLocalDiffeomorphAt_proj q, c.preservesAt_proj q⟩
  · exact (hκ θ ▸ hs'.preservesAt i _ (hw θ)).comp (hT.2 _)
      ((hκ θ ▸ hs'.isLocalDiffeomorphAt i _ (hw θ)).mdifferentiableAt (by simp))
      ((hT.1 _).mdifferentiableAt (by simp))
  · exact funext (fun θ => (h4 θ).self_of_nhds) ▸ hi'
  · obtain ⟨x, hx⟩ := (h2 i _ (hw θ)).self_of_nhds
    exact ⟨_, (hκ θ ▸ hx).symm⟩
  · exact (hκ θ ▸ hs.preservesAt i _ (hw θ)).comp (hT.2 _)
      ((hκ θ ▸ hs.isLocalDiffeomorphAt i _ (hw θ)).mdifferentiableAt (by simp))
      ((hT.1 _).mdifferentiableAt (by simp))

/-- **The parities in the cover.**  The circles of the handles have the same parities as below, if
no turn bounds. -/
theorem tubeParity_firstTube_eq (i : Fin g) :
    tubeParity (firstTube (e' i)) = tubeParity (firstTube (e i)) :=
  tubeParity_comp_eq hz hm L hs hs' he i isPositive_firstModel (κ := fun θ => (θ, 1))
    (firstTube_zero id) (fun _ => .inr rfl) fun _ _ h => (Prod.ext_iff.1 h).1

/-- The same for the second circles. -/
theorem tubeParity_secondTube_eq (i : Fin g) :
    tubeParity (secondTube (e' i)) = tubeParity (secondTube (e i)) :=
  tubeParity_comp_eq hz hm L hs hs' he i isPositive_secondModel (κ := fun θ => (1, θ))
    (secondTube_zero id) (fun _ => .inl rfl) fun _ _ h => (Prod.ext_iff.1 h).2

end Parity

end Lift

end RootCover

end HandleCalculus.Gompf
