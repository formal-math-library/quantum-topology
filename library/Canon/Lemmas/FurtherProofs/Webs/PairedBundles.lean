/-
Pairs of marked bundles in the charts of two atlases of one cobordism.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinOn
import Canon.Lemmas.FurtherProofs.FoamMaps.PartMarked
import Canon.Lemmas.FurtherProofs.FoamMaps.UnionEnds

/-!
# Pairs of marked bundles

Two data on one cobordism of webs may have atlases of their own.  Then each marked connection in the
charts of one of them is paired with one in the charts of the other.

## Main definition

* `InstantonWeb.CylinderCobordism.ArePaired`: marked connections in the charts of two atlases which
  are parts of one.

## Main result

* `InstantonWeb.CylinderCobordism.exists_pairs`: pairs for two finite sets of marked bundles.
-/

open scoped Manifold
open Set FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb

section Swap

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A A' : BifoldAtlas n I M S}

/-- The order of the two atlases does not matter. -/
private theorem exists_isPart_swap (h : A.HasLifts A') (h' : A'.HasLifts A)
    {c : MarkedConnection A U w} {d : MarkedConnection A' U w}
    {R : MarkedConnection (A'.union A h' h) U w} (hd : d.IsPart R Sum.inl)
    (hc : c.IsPart R Sum.inr) :
    ∃ R' : MarkedConnection (A.union A' h h') U w, c.IsPart R' Sum.inl ∧ d.IsPart R' Sum.inr ∧
      ∀ i j x, A.IsCopy A' i j → A.IsRegularPoint i x →
        R.bundle.transition (.inl j) (.inr i) x x = 1 →
          R'.bundle.transition (.inl i) (.inr j) x x = 1 := by
  have hs : (A.union A' h h').IsPart (A'.union A h' h) Sum.swap :=
    ⟨Sum.rec (fun _ => rfl) fun _ => rfl, Sum.rec (fun _ => rfl) fun _ => rfl,
      Sum.rec (fun _ => rfl) fun _ => rfl⟩
  have hp : FurtherProofs.FoamMaps.IsPart (A.union A' h h') (A'.union A h' h) id Sum.swap :=
    ⟨Function.injective_id, hs.axes_eq, hs.domain_eq, fun i x _ => congrFun (hs.chart_eq i) x⟩
  obtain ⟨K, hK, hK'⟩ := SpinLift.exists_part (P := hp.bundle R.bundle) hs (subset_univ _)
    (fun _ _ => rfl) R.spin fun m hm => by
      obtain ⟨⟨i | i, V⟩, hV⟩ := R.spin.exists_piece m hm
      exacts [⟨.inr i, V, hV⟩, ⟨.inl i, V, hV⟩]
  have h1 {i V} (hV : (Sum.inr i, V) ∈ R.spin.pieces) : (Sum.inl i, V) ∈ K.pieces :=
    hK' (.inl i, V) hV
  have h2 {i V} (hV : (Sum.inl i, V) ∈ R.spin.pieces) : (Sum.inr i, V) ∈ K.pieces :=
    hK' (.inr i, V) hV
  refine ⟨⟨hp.bundle R.bundle, fun i => R.form i.swap, hp.isConnection R.isConnection, K,
    (hK.isMarking_iff hs (subset_univ _) Sum.swap_leftInverse.injective fun _ _ => rfl).2
      R.isMarking⟩,
    ⟨hc.bundle, hc.form_eq, fun hp => h1 (hc.mem_pieces hp), fun hp hq =>
      (hK.lift_eq (h1 (hc.mem_pieces hp)) (h1 (hc.mem_pieces hq))).symm.trans (hc.lift_eq hp hq)⟩,
    ⟨hd.bundle, hd.form_eq, fun hp => h2 (hd.mem_pieces hp), fun hp hq =>
      (hK.lift_eq (h2 (hd.mem_pieces hp)) (h2 (hd.mem_pieces hq))).symm.trans (hd.lift_eq hp hq)⟩,
    fun i j x hij hx h3 => ?_⟩
  have h4 := R.bundle.transition_comp (.inl j) (.inr i) (.inl j) x x x (hij.isRegularPoint hx) hx
    (hij.isRegularPoint hx) (hij.eqOn_chart hx.1).symm (hij.eqOn_chart hx.1)
  rw [h3, mul_one] at h4
  exact h4.trans (R.bundle.transition_self (.inl j) x (hij.isRegularPoint hx))

end Swap

namespace CylinderCobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {S₄ U₄ w₄ : Set (ℝ × M)} {A : BifoldAtlas 3 I M S}
  {A' : BifoldAtlas 3 I M S'} {g : BifoldMetric A} {π : Perturbation A U w} {g' : BifoldMetric A'}
  {π' : Perturbation A' U' w'} {X Y : CylinderCobordism g π g' π' S₄ U₄ w₄}

/-- The marked connections `c` and `d` in the charts of two atlases have the limits `α` and `β`.
They are parts of one marked connection, whose frames on the ends are the same in both atlases. -/
structure ArePaired (h : X.atlas.HasLifts Y.atlas) (h' : Y.atlas.HasLifts X.atlas)
    (α : MarkedConnection A U w) (β : MarkedConnection A' U' w')
    (c : MarkedConnection X.atlas U₄ w₄) (d : MarkedConnection Y.atlas U₄ w₄) : Prop where
  left : X.left.IsAsymptotic c α (Iic (-1))
  right : X.right.IsAsymptotic c β (Ici 2)
  left' : Y.left.IsAsymptotic d α (Iic (-1))
  right' : Y.right.IsAsymptotic d β (Ici 2)
  exists_isPart : ∃ R : MarkedConnection (X.atlas.union Y.atlas h h') U₄ w₄,
    c.IsPart R Sum.inl ∧ d.IsPart R Sum.inr ∧
      (∀ i x t, A.IsRegularPoint i x → t < 0 → R.bundle.transition (.inl (X.left.index i))
        (.inr (Y.left.index i)) (timeCons t x) (timeCons t x) = 1) ∧
      ∀ i x t, A'.IsRegularPoint i x → 1 < t → R.bundle.transition (.inl (X.right.index i))
        (.inr (Y.right.index i)) (timeCons t x) (timeCons t x) = 1

variable {h : X.atlas.HasLifts Y.atlas} {h' : Y.atlas.HasLifts X.atlas}
  {α α₁ : MarkedConnection A U w} {β β₁ : MarkedConnection A' U' w'}
  {c c₁ : MarkedConnection X.atlas U₄ w₄} {d d₁ : MarkedConnection Y.atlas U₄ w₄}

/-- The two atlases may be exchanged. -/
theorem ArePaired.symm (hcd : ArePaired h h' α β c d) : ArePaired h' h α β d c := by
  obtain ⟨h1, h2, h3, h4, R, hc, hd, hR, hR'⟩ := hcd
  obtain ⟨R', hd', hc', h5⟩ := exists_isPart_swap h' h hc hd
  exact ⟨h3, h4, h1, h2, R', hd', hc', fun i x t hx ht => h5 _ _ _ (Y.left.isCopy_index X.left i)
    ((Y.left.isPiece isOpen_Iio).isRegularPoint_iff.2 ⟨ht, hx⟩) (hR i x t hx ht),
    fun i x t hx ht => h5 _ _ _ (Y.right.isCopy_index X.right i)
      ((Y.right.isPiece isOpen_Ioi).isRegularPoint_iff.2 ⟨ht, hx⟩) (hR' i x t hx ht)⟩

/-- Paired marked bundles are isomorphic in both atlases. -/
theorem ArePaired.sameBundle_iff (hcd : ArePaired h h' α β c d)
    (hcd₁ : ArePaired h h' α₁ β₁ c₁ d₁) : c.SameBundle c₁ ↔ d.SameBundle d₁ := by
  obtain ⟨R, hc, hd, -⟩ := hcd.exists_isPart
  obtain ⟨R', hc', hd', -⟩ := hcd₁.exists_isPart
  exact (hc.exists_iso_iff (BifoldAtlas.isPart_inl h h') hc').trans
    (hd.exists_iso_iff (BifoldAtlas.isPart_inr h h') hd').symm

/-- **Each marked connection** with reduced limits is paired with another one. -/
theorem exists_arePaired_right (h : X.atlas.HasLifts Y.atlas) (h' : Y.atlas.HasLifts X.atlas)
    (hY : ∀ i, Convex ℝ (Y.atlas.domain i)) (hα : α.IsReduced) (hβ : β.IsReduced)
    (hcα : X.left.IsAsymptotic c α (Iic (-1))) (hcβ : X.right.IsAsymptotic c β (Ici 2)) :
    ∃ d, ArePaired h h' α β c d :=
  have ⟨d, R, hc, hd, h1, h2, h3, h4⟩ := exists_isAsymptotic h h' hY hcα hcβ hα hβ
  ⟨d, hcα, hcβ, h1, h2, R, hc, hd, h3, h4⟩

variable (h h')

/-- **Pairs for two finite sets** of marked bundles. -/
theorem exists_pairs (hX : ∀ i, Convex ℝ (X.atlas.domain i)) (hY : ∀ i, Convex ℝ (Y.atlas.domain i))
    {p : MarkedConnection A U w → MarkedConnection A' U' w' → Prop}
    (hp : ∀ α β, p α β → α.IsReduced ∧ β.IsReduced) {s : Finset (MarkedConnection X.atlas U₄ w₄)}
    {t : Finset (MarkedConnection Y.atlas U₄ w₄)}
    (hs : ∀ c ∈ s, ∃ α β, p α β ∧ X.left.IsAsymptotic c α (Iic (-1)) ∧
      X.right.IsAsymptotic c β (Ici 2))
    (ht : ∀ d ∈ t, ∃ α β, p α β ∧ Y.left.IsAsymptotic d α (Iic (-1)) ∧
      Y.right.IsAsymptotic d β (Ici 2)) :
    ∃ (κ : Type) (_ : Fintype κ) (c : κ → MarkedConnection X.atlas U₄ w₄)
      (d : κ → MarkedConnection Y.atlas U₄ w₄),
      (∀ i, ∃ α β, p α β ∧ ArePaired h h' α β (c i) (d i)) ∧
        (∀ i k, (c i).SameBundle (c k) → i = k) ∧ (∀ i k, (d i).SameBundle (d k) → i = k) ∧
          (∀ c' ∈ s, ∃ i, (c i).SameBundle c') ∧ ∀ d' ∈ t, ∃ i, (d i).SameBundle d' := by
  have h1 (c : s) : ∃ d α β, p α β ∧ ArePaired h h' α β c d := by
    obtain ⟨α, β, hαβ, hα, hβ⟩ := hs c c.2
    obtain ⟨d, hd⟩ := exists_arePaired_right h h' hY (hp _ _ hαβ).1 (hp _ _ hαβ).2 hα hβ
    exact ⟨d, α, β, hαβ, hd⟩
  have h2 (d : t) : ∃ c α β, p α β ∧ ArePaired h h' α β c d := by
    obtain ⟨α, β, hαβ, hα, hβ⟩ := ht d d.2
    obtain ⟨c, hc⟩ := exists_arePaired_right h' h hX (hp _ _ hαβ).1 (hp _ _ hαβ).2 hα hβ
    exact ⟨c, α, β, hαβ, hc.symm⟩
  choose f hf using h1
  choose g hg using h2
  let c : s ⊕ t → MarkedConnection X.atlas U₄ w₄ := Sum.elim (↑) g
  let d : s ⊕ t → MarkedConnection Y.atlas U₄ w₄ := Sum.elim f (↑)
  have hcd (i) : ∃ α β, p α β ∧ ArePaired h h' α β (c i) (d i) := Sum.rec hf hg i
  have h3 (i k) : (c i).SameBundle (c k) ↔ (d i).SameBundle (d k) := by
    obtain ⟨_, _, -, hi⟩ := hcd i
    obtain ⟨_, _, -, hk⟩ := hcd k
    exact hi.sameBundle_iff hk
  -- one pair of each class
  let R : Setoid (s ⊕ t) := ⟨fun i k => (c i).SameBundle (c k), fun i => .refl _, .symm, .trans⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient R)
  have h4 (i) : (c (e.symm (e ⟦i⟧)).out).SameBundle (c i) := by
    rw [e.symm_apply_apply]
    exact Quotient.mk_out (s := R) i
  have h5 (i k) (h : (c (e.symm i).out).SameBundle (c (e.symm k).out)) : i = k :=
    e.symm.injective (Quotient.out_equiv_out.1 h)
  exact ⟨Fin n, inferInstance, fun i => c (e.symm i).out, fun i => d (e.symm i).out,
    fun i => hcd _, h5, fun i k h => h5 i k ((h3 _ _).2 h), fun c' hc => ⟨_, h4 (.inl ⟨c', hc⟩)⟩,
    fun d' hd => ⟨_, (h3 _ _).1 (h4 (.inr ⟨d', hd⟩))⟩⟩

end CylinderCobordism

end InstantonWeb
