import Canon.Lemmas.LatticeConjectures.WalkerWang.General.CurveInvariant
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.FamilyKernels
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.TimeWord

/-!
# Channels along one curve

Let the bundles of a network be decomposed into channels, one at each point of one curve on each
edge. When the family of a vertex vanishes unless the channels extend to its corners without
change along the chords and the changes of sheet, and is the family of the curve in a channel
when they are constant, the operator is the sum over the channels of the operators of the curve:
a channel that is constant along chords and sides takes one value on the curve.

## Main definitions

* `LatticeConjectures.Modular.channelKernels`: kernels of families in given channels.

## Main results

* `LatticeConjectures.Modular.networkOperator_eq_zero_of_root`: a vanishing root.
* `LatticeConjectures.Modular.networkOperator_eq_sum_channels`: the collapse.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u v

namespace LatticeConjectures.Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {act : P → Bool} {M : Type u} [Fintype M] [DecidableEq M]
  {T : FusionTheory M}

/-- The points of a bundle. -/
theorem mem_bundleWord {dir : E → D} {e : E} {top : Bool} {x : Γ.SidePoint L.mid L.corner} :
    x ∈ bundleWord L act dir e top ↔
      (x.1 = dir e ∧ x.2.1 = false ∧ x.2.2.1 = top) ∧ act (pointCurve L x) = true := by
  simp only [bundleWord, selectPoints, edgeWord, List.mem_filter, mem_sideWord]

variable {b : {dir : E → D // Γ.IsBranching dir}}

/-- Seen from the tail, a selected point on the middle of an edge is in the bundle of the edge. -/
theorem edgePoint_mem_bundleWord {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false)
    (hp : act (pointCurve L x) = true) :
    ∃ top, edgePoint L b.1 x ∈ bundleWord L act b.1 (Γ.edge x.1) top := by
  refine ⟨(edgePoint L b.1 x).2.2.1, mem_bundleWord.2 ?_⟩
  by_cases h : b.1 (Γ.edge x.1) = x.1
  · rw [edgePoint, if_pos h]
    exact ⟨⟨h.symm, hx, rfl⟩, hp⟩
  · rw [edgePoint, if_neg h, pointCurve_joinPoint]
    exact ⟨⟨(joinPoint_dart_of_mid hx).trans (b.2.dir_edge_eq_flip h).symm,
      (joinPoint_side x).trans hx, rfl⟩, hp⟩

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {X : E → T.Obj}

/-- A network with a root whose kernel vanishes vanishes. -/
theorem networkOperator_eq_zero_of_root (hΓ : Γ.IsTrivalent) {K : BundleKernels Γ b X} {r : D}
    (hr : Γ.IsRoot b.1 r) (hK : K r = 0) : networkOperator Γ b X K = 0 := by
  classical
  have hw := networkOperator_smul hΓ (b := b) (fun v => if v = Γ.vert r then (0 : ℂ) else 1) K
  rw [Finset.prod_eq_zero (f := fun v => if v = Γ.vert r then (0 : ℂ) else 1)
    (Finset.mem_univ (Γ.vert r)) (if_pos rfl)] at hw
  refine Eq.trans (networkOperator_congr hΓ fun r' hr' => ?_)
    (hw.trans (ContinuousLinearMap.ext fun z => zero_smul ℂ _))
  funext a b' c ψ w
  by_cases hv : Γ.vert r' = Γ.vert r
  · obtain rfl := b.2.isRoot_unique hΓ hv hr' hr
    rw [hK]
    simp
  · simp [hv]

/-- The kernels of families in bundles that are cut down by morphisms. -/
noncomputable def channelKernels
    (F : ∀ r, SplitFamily (X (Γ.edge r)) (X (Γ.edge (Γ.firstLeg b.1 r)))
      (X (Γ.edge (Γ.secondLeg b.1 r))))
    (q : ∀ e, Σ Y : T.Obj, X e ⟶ Y) : BundleKernels Γ b fun e => (q e).1 := fun r =>
  if b.1 (Γ.edge r) = r then
    ((F r).restrict (adjointHom (q _).2) (q _).2 (q _).2).mirror.kernel
  else ((F r).restrict (adjointHom (q _).2) (q _).2 (q _).2).kernel

omit [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- Where the family of a vertex vanishes in given channels, so does its kernel. -/
theorem channelKernels_eq_zero {F : ∀ r, SplitFamily (X (Γ.edge r)) (X (Γ.edge (Γ.firstLeg b.1 r)))
      (X (Γ.edge (Γ.secondLeg b.1 r)))} {q : ∀ e, Σ Y : T.Obj, X e ⟶ Y} {r : D}
    (h : ∀ A A', ((F r).restrict (adjointHom (q _).2) (q _).2 (q _).2).app A A' = 0) :
    channelKernels F q r = 0 := by
  have hs : ((F r).restrict (adjointHom (q _).2) (q _).2 (q _).2).kernel = 0 := by
    funext a b' c ψ w
    simp only [SplitFamily.kernel, h, Limits.comp_zero]
    rfl
  simp only [channelKernels]
  split_ifs
  · funext a b' c ψ w
    rw [SplitFamily.kernel_mirror, hs]
    exact Matrix.map_zero _ (star_zero _)
  · exact hs

omit [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- Where the family of a vertex is that of the curve in given channels, so is its kernel. -/
theorem channelKernels_eq_netKernels {F : ∀ r, SplitFamily (X (Γ.edge r))
      (X (Γ.edge (Γ.firstLeg b.1 r))) (X (Γ.edge (Γ.secondLeg b.1 r)))} {lab : P → M}
    {B : T.Braiding} {g : ∀ e, X e ⟶ netBundle L act b.1 T lab e} {r : D}
    (h : ∀ A A', ((F r).restrict (adjointHom (g _)) (g _) (g _)).app A A' =
      (netFamily L act b.1 lab B r (decide (b.1 (Γ.edge r) = r))).app A A') :
    channelKernels F (fun e => ⟨_, g e⟩) r = netKernels L act lab B b r := by
  have hs : ((F r).restrict (adjointHom (g _)) (g _) (g _)).kernel =
      (netFamily L act b.1 lab B r (decide (b.1 (Γ.edge r) = r))).kernel := by
    funext a b' c ψ w
    simp only [SplitFamily.kernel, h]
  simp only [channelKernels, netKernels]
  by_cases ho : b.1 (Γ.edge r) = r
  · simp only [ho, decide_true] at hs
    simp only [if_pos ho]
    funext a b' c ψ w
    rw [SplitFamily.kernel_mirror, SplitFamily.kernel_mirror, hs]
  · simp only [ho, decide_false] at hs
    simp only [if_neg ho]
    exact hs

/-- **Channels along one curve.** Decomposed into channels that may change at no chord and at no
side, a network is the sum over the channels of the operators of the curve. -/
theorem networkOperator_eq_sum_channels {p₀ : P} (hact : ∀ q, act q = true ↔ q = p₀)
    (B : T.Braiding) {κ : Type v} [Fintype κ] (k₀ : κ) (u : κ → M) {K : BundleKernels Γ b X}
    (F : ∀ r, SplitFamily (X (Γ.edge r)) (X (Γ.edge (Γ.firstLeg b.1 r)))
      (X (Γ.edge (Γ.secondLeg b.1 r))))
    (hK : ∀ r, Γ.IsRoot b.1 r →
      K r = if b.1 (Γ.edge r) = r then (F r).mirror.kernel else (F r).kernel)
    (g : ∀ e (ch : Γ.SidePoint L.mid L.corner → κ),
      X e ⟶ (tensor T.Obj).obj (pointsPair T (fun x => (u (ch x), isExit L x))
          (bundleWord L act b.1 e)))
    (hcongr : ∀ e ch ch', (∀ top, ∀ x ∈ bundleWord L act b.1 e top, ch x = ch' x) →
      (⟨_, g e ch⟩ : Σ Y : T.Obj, X e ⟶ Y) = ⟨_, g e ch'⟩)
    (hsum : ∀ e, ∀ S : Finset (Γ.SidePoint L.mid L.corner → κ),
      (∀ ch, ch ∈ S ↔ ∀ x, (¬∃ top, x ∈ bundleWord L act b.1 e top) → ch x = k₀) →
      ∑ ch ∈ S, g e ch ≫ adjointHom (g e ch) = 𝟙 (X e))
    (hconst : ∀ r, Γ.IsRoot b.1 r → ∀ k A A',
      ((F r).restrict (adjointHom (g _ fun _ => k)) (g _ fun _ => k) (g _ fun _ => k)).app A A' =
        (netFamily L act b.1 (fun _ => u k) B r (decide (b.1 (Γ.edge r) = r))).app A A')
    (hzero : ∀ r, Γ.IsRoot b.1 r → ∀ ch, (∀ x, ch (joinPoint x) = ch x) →
      (¬∃ ext : Γ.SidePoint L.mid L.corner → κ, ∀ x, Γ.vert x.1 = Γ.vert r → pointCurve L x = p₀ →
        (x.2.1 = false → ext x = ch x) ∧ ext (L.chord x) = ext x ∧
          (x.2.1 = true → ext (joinPoint x) = ext x)) →
      ∀ A A', ((F r).restrict (adjointHom (g _ ch)) (g _ ch) (g _ ch)).app A A' = 0) :
    networkOperator Γ b X K = ∑ k, netOperator L act (fun _ => u k) B b := by
  classical
  have hΓ := L.trivalent
  let S : E → Finset (Γ.SidePoint L.mid L.corner → κ) := fun e =>
    Fintype.piFinset fun x =>
      if ∃ top, x ∈ bundleWord L act b.1 e top then Finset.univ else {k₀}
  have hS : ∀ e ch, ch ∈ S e ↔ ∀ x, (¬∃ top, x ∈ bundleWord L act b.1 e top) → ch x = k₀ := by
    intro e ch
    simp only [S, Fintype.mem_piFinset]
    refine forall_congr' fun x => ?_
    by_cases h : ∃ top, x ∈ bundleWord L act b.1 e top <;> simp [h]
  -- the decomposition
  rw [networkOperator_eq_sum_of_families hΓ (ι := fun e => S e)
    (W := fun e c => (tensor T.Obj).obj
      (pointsPair T (fun x => (u (c.1 x), isExit L x)) (bundleWord L act b.1 e)))
    (K' := fun σ => channelKernels F fun e => ⟨_, g e (σ e).1⟩) F
    (fun σ r => (F r).restrict (adjointHom (g _ (σ _).1)) (g _ (σ _).1) (g _ (σ _).1))
    (fun e c => g e c.1)
    (fun e => (Finset.sum_coe_sort (S e) fun ch => g e ch ≫ adjointHom (g e ch)).trans
      (hsum e (S e) (hS e)))
    hK (fun σ r _ => rfl) fun σ r _ A A' => rfl]
  -- the channel read at the tails
  let glue : (∀ e, S e) → Γ.SidePoint L.mid L.corner → κ := fun σ x =>
    if x.2.1 = false then (σ (Γ.edge x.1)).1 (edgePoint L b.1 x) else k₀
  have hglue : ∀ σ x, glue σ (joinPoint x) = glue σ x := by
    intro σ x
    by_cases hx : x.2.1 = false
    · simp only [glue, joinPoint_side, hx, if_true, edgePoint_joinPoint L b.2 hx]
      exact congrArg (fun e => (σ e).1 (edgePoint L b.1 x))
        ((congrArg Γ.edge (joinPoint_dart_of_mid hx)).trans (Γ.edge_flip_apply x.1))
    · simp only [glue, joinPoint_side, if_neg hx]
  have hread : ∀ σ e top, ∀ x ∈ bundleWord L act b.1 e top, glue σ x = (σ e).1 x := by
    intro σ e top x hx
    obtain ⟨⟨hd, hc, -⟩, -⟩ := mem_bundleWord.1 hx
    have he : Γ.edge x.1 = e := (congrArg Γ.edge hd).trans (b.2.1 e)
    have ht : edgePoint L b.1 x = x := if_pos (by rw [he, hd])
    simp only [glue, if_pos hc, ht]
    rw [he]
  -- one term
  let term : (∀ e, Σ Y : T.Obj, X e ⟶ Y) → _ := fun q =>
    networkOperator Γ b (fun e => (q e).1) (channelKernels F q)
  change ∑ σ : ∀ e, S e, term (fun e => ⟨_, g e (σ e).1⟩) = _
  have hterm : ∀ σ : ∀ e, S e,
      term (fun e => ⟨_, g e (σ e).1⟩) = term (fun e => ⟨_, g e (glue σ)⟩) := fun σ =>
    congrArg term (funext fun e => hcongr e _ _ fun top x hx => (hread σ e top x hx).symm)
  have honly : ∀ σ : ∀ e, S e, term (fun e => ⟨_, g e (σ e).1⟩) ≠ 0 →
      ∃ k, ∀ e top, ∀ x ∈ bundleWord L act b.1 e top, (σ e).1 x = k := by
    intro σ hσ
    have hv : ∀ v, ∃ ext : Γ.SidePoint L.mid L.corner → κ, ∀ x, Γ.vert x.1 = v →
        pointCurve L x = p₀ → (x.2.1 = false → ext x = glue σ x) ∧ ext (L.chord x) = ext x ∧
          (x.2.1 = true → ext (joinPoint x) = ext x) := by
      intro v
      obtain ⟨r, ⟨rfl, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ v
      by_contra hno
      refine hσ ((hterm σ).trans ?_)
      exact networkOperator_eq_zero_of_root hΓ hr
        (channelKernels_eq_zero (hzero r hr (glue σ) (hglue σ) hno))
    choose ext hext using hv
    let f : Γ.SidePoint L.mid L.corner → κ := fun x => ext (Γ.vert x.1) x
    have hf : ∀ x, pointCurve L x = p₀ → f x = f (L.start p₀) := fun x hx => by
      refine eq_start_of_invariant (fun y hy => ?_) (fun y hy => ?_) hx
      · simp only [f, L.chord_vert]
        exact (hext _ y rfl hy).2.1
      · have hj : pointCurve L (joinPoint y) = p₀ := (pointCurve_joinPoint y).trans hy
        obtain ⟨d, _ | _, top, i⟩ := y
        · simp only [f]
          rw [(hext _ _ rfl hy).1 rfl, (hext _ _ rfl hj).1 rfl, hglue]
        · exact (hext _ _ rfl hy).2.2 rfl
    refine ⟨f (L.start p₀), fun e top x hx => ?_⟩
    obtain ⟨⟨-, hc, -⟩, hp⟩ := mem_bundleWord.1 hx
    rw [← hread σ e top x hx, ← (hext _ x rfl ((hact _).1 hp)).1 hc]
    exact hf x ((hact _).1 hp)
  -- the constant choices
  let const : κ → ∀ e, S e := fun k e =>
    ⟨fun x => if ∃ top, x ∈ bundleWord L act b.1 e top then k else k₀, (hS e _).2 fun x h =>
        if_neg h⟩
  refine (Fintype.sum_of_injective const ?_ _ _ ?_ fun k => ?_).symm
  · intro k k' h
    have hp : pointCurve L (L.start p₀) = p₀ := eq_pointCurve (Or.inl ⟨0, rfl⟩)
    obtain ⟨top, ht⟩ := edgePoint_mem_bundleWord (act := act) (b := b) (L.start_mid p₀)
      ((hact _).2 hp)
    have h' := congrFun (congrArg Subtype.val (congrFun h (Γ.edge (L.start p₀).1)))
      (edgePoint L b.1 (L.start p₀))
    simpa [const, show ∃ top, _ ∈ bundleWord L act b.1 _ top from ⟨top, ht⟩] using h'
  · intro σ hσ
    by_contra h
    obtain ⟨k, hk⟩ := honly σ h
    refine hσ ⟨k, funext fun e => Subtype.ext (funext fun x => ?_)⟩
    simp only [const]
    split_ifs with hx
    · obtain ⟨top, hx⟩ := hx
      exact (hk e top x hx).symm
    · exact ((hS e _).1 (σ e).2 x hx).symm
  · have hk : (fun e => (⟨_, g e (const k e).1⟩ : Σ Y : T.Obj, X e ⟶ Y)) =
        fun e => ⟨_, g e fun _ => k⟩ :=
      funext fun e => hcongr e _ _ fun top x hx => if_pos ⟨top, hx⟩
    refine Eq.trans ?_ (congrArg term hk).symm
    exact (networkOperator_congr hΓ fun r hr =>
      channelKernels_eq_netKernels (lab := fun _ => u k) (B := B)
        (g := fun e => g e fun _ => k) (hconst r hr k)).symm

end LatticeConjectures.Modular
