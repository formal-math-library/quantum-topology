import Canon.FurtherTheory.StolzTeichner.Twist
import Canon.Lemmas.FurtherTheory.StolzTeichner.FreeFamily

/-!
# Local frames

Maps out of a family of topological vector spaces may be given locally, and on a frame when the
family is free of finite rank near every parameter.

## Main definitions

* `FurtherTheory.ModuleSheaf.IsFrame V e`: the even sections `e` on an open set are a basis of `V`
  over it.

## Main results

* `FurtherTheory.ModuleSheaf.existsUnique_hom`: maps of families may be given on small open sets.
* `FurtherTheory.ModuleSheaf.existsUnique_hom_of_frames`: maps out of a locally free family may be
  given by a relation between sections that is a map on local frames.
* `FurtherTheory.ModuleSheaf.BaseChange.isPullback_of_frames`,
  `FurtherTheory.ModuleSheaf.Bilinear.isTensorOver_of_frames`: pullbacks and tensor products can be
  recognised on local frames.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

namespace ModuleSheaf

variable {S T : CSManifold.{u}} {V V' W : ModuleSheaf S}

section Cover

variable {ι : Type u} {U : Opens S.space} {O : ι → Opens S.space}

/-- Sections on open sets that cover `U` and agree on the intersections are the restrictions of a
unique section on `U`. -/
theorem existsUnique_glue (V : ModuleSheaf S) (hO : ∀ i, O i ≤ U) (hU : ∀ s ∈ U, ∃ i, s ∈ O i)
    (x : ∀ i, V.sections (O i)) (hx : ∀ i j, V.restrict (inf_le_left : O i ⊓ O j ≤ O i) (x i) =
      V.restrict (inf_le_right : O i ⊓ O j ≤ O j) (x j)) :
    ∃! y : V.sections U, ∀ i, V.restrict (hO i) y = x i := by
  obtain rfl : U = iSup O :=
    le_antisymm (fun x hx => Opens.mem_iSup.2 (hU x hx)) (iSup_le hO)
  exact V.glue O x hx

/-- The sections on `U` carry the topology induced from those on open sets that cover `U`. -/
theorem isInducing_restrict_cover (V : ModuleSheaf S) (hO : ∀ i, O i ≤ U)
    (hU : ∀ s ∈ U, ∃ i, s ∈ O i) :
    Topology.IsInducing fun (y : V.sections U) i => V.restrict (hO i) y := by
  obtain rfl : U = iSup O :=
    le_antisymm (fun x hx => Opens.mem_iSup.2 (hU x hx)) (iSup_le hO)
  exact V.isInducing_restrict O

end Cover

/-- A map of families may be given on the open sets of a cover and their open subsets. -/
theorem existsUnique_hom {P : Opens S.space → Prop} (hP : ∀ {U U'}, U ≤ U' → P U' → P U)
    (hS : ∀ s, ∃ U, s ∈ U ∧ P U)
    (l : ∀ U, P U → V.sections U →ₗ[S.functions U] W.sections U) (hc : ∀ U h, Continuous (l U h))
    (hn : ∀ {U U'} (h : U ≤ U') (h' : P U') x,
      l U (hP h h') (V.restrict h x) = W.restrict h (l U' h' x))
    (hp : ∀ U h x, l U h (V.parity U x) = W.parity U (l U h x)) :
    ∃! L : Hom (.id S) V W, ∀ U h, L.linearMap U = l U h := by
  choose N hN hPN using hS
  have hP' : ∀ U s, P (U ⊓ N s) := fun U s => hP inf_le_right (hPN s)
  have key : ∀ U, ∃ A : V.sections U →ₗ[S.functions U] W.sections U, ∀ x y, A x = y ↔ ∀ s,
      W.restrict (inf_le_left : U ⊓ N s ≤ U) y = l _ (hP' U s) (V.restrict inf_le_left x) := by
    intro U
    choose A hA hu using fun x : V.sections U => W.existsUnique_glue (fun _ => inf_le_left)
      (fun s hs => ⟨s, hs, hN s⟩) (fun s => l _ (hP' U s) (V.restrict inf_le_left x))
        fun s t => by rw [← hn, ← hn, V.restrict_restrict, V.restrict_restrict]
    exact ⟨{
      toFun := A
      map_add' := fun x y => (hu _ _ fun s => by
        rw [map_add, map_add, map_add, hA, hA]).symm
      map_smul' := fun a x => (hu _ _ fun s => by
        rw [RingHom.id_apply, W.restrict_smul, hA, V.restrict_smul, map_smul]).symm },
      fun x y => ⟨fun h => h ▸ hA x, fun h => (hu x y h).symm⟩⟩
  choose A hA using key
  have hA' : ∀ U x s, W.restrict (inf_le_left : U ⊓ N s ≤ U) (A U x) =
      l _ (hP' U s) (V.restrict inf_le_left x) := fun U x => (hA U x _).1 rfl
  refine ⟨.ofLinear A (fun U => ?_) (fun {U U'} h x => (hA U _ _).2 fun s => ?_)
    fun U x => (hA U _ _).2 fun s => ?_, fun U h => LinearMap.ext fun x =>
      (hA U x _).2 fun s => (hn _ h x).symm, fun L hL => Hom.ext_app fun U x =>
        ((hA U x _).2 fun s => ?_).symm⟩
  · exact (W.isInducing_restrict_cover (fun _ => inf_le_left)
      fun s hs => ⟨s, hs, hN s⟩).continuous_iff.2 (continuous_pi fun s =>
        ((hc _ (hP' U s)).comp (V.continuous_restrict inf_le_left)).congr fun x => (hA' U x s).symm)
  · rw [W.restrict_restrict, ← W.restrict_restrict (inf_le_inf_right (N s) h) inf_le_left, hA',
      ← hn, V.restrict_restrict, V.restrict_restrict]
  · rw [W.restrict_parity, hA', V.restrict_parity, hp]
  · exact (L.app_restrict _ x).symm.trans (DFunLike.congr_fun (hL _ (hP' U s)) _)

section Frame

variable {N : Opens S.space} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

/-- Even sections `e` on an open set `N` form a frame of `V` if their combinations identify tuples
of functions with sections, on every open subset of `N`. -/
def IsFrame (V : ModuleSheaf S) (e : ι → V.sections N) : Prop :=
  (∀ i, V.parity N (e i) = e i) ∧ ∀ U (h : U ≤ N),
    @IsHomeomorph _ _ (@Pi.topologicalSpace ι _ fun _ => S.functionsTopology U) _
      (Fintype.linearCombination (S.functions U) fun i => V.restrict h (e i))

namespace IsFrame

variable {e : ι → V.sections N} (he : V.IsFrame e) {U : Opens S.space}

include he in
theorem bijective (h : U ≤ N) : Function.Bijective
    (Fintype.linearCombination (S.functions U) fun i => V.restrict h (e i)) := by
  let := S.functionsTopology U
  exact (he.2 U h).bijective

include he in
theorem exists_eq_sum (h : U ≤ N) (x : V.sections U) :
    ∃ a : ι → S.functions U, x = ∑ i, a i • V.restrict h (e i) := by
  obtain ⟨a, rfl⟩ := (he.bijective h).surjective x
  exact ⟨a, Fintype.linearCombination_apply _ _ _⟩

include he in
theorem eq_of_sum_eq (h : U ≤ N) {a b : ι → S.functions U}
    (hab : ∑ i, a i • V.restrict h (e i) = ∑ i, b i • V.restrict h (e i)) : a = b :=
  (he.bijective h).injective (by simpa only [Fintype.linearCombination_apply] using hab)

/-- The linear map on the sections over a subset of `N` with given values on a frame. -/
def lift (w : ι → W.sections N) (h : U ≤ N) : V.sections U →ₗ[S.functions U] W.sections U :=
  (Fintype.linearCombination (S.functions U) fun i => W.restrict h (w i)).comp
    (LinearEquiv.ofBijective _ (he.bijective h)).symm.toLinearMap

theorem lift_sum (w : ι → W.sections N) (h : U ≤ N) (a : ι → S.functions U) :
    he.lift w h (∑ i, a i • V.restrict h (e i)) = ∑ i, a i • W.restrict h (w i) := by
  rw [← Fintype.linearCombination_apply, ← Fintype.linearCombination_apply]
  exact congrArg (Fintype.linearCombination (S.functions U) fun i => W.restrict h (w i))
    ((LinearEquiv.ofBijective _ (he.bijective h)).symm_apply_apply a)

theorem lift_apply (w : ι → W.sections N) (h : U ≤ N) (i : ι) :
    he.lift w h (V.restrict h (e i)) = W.restrict h (w i) := by
  classical
  simpa [ite_smul] using he.lift_sum w h (Pi.single i 1)

theorem continuous_lift (w : ι → W.sections N) (h : U ≤ N) : Continuous (he.lift w h) := by
  let := S.functionsTopology U
  refine (he.2 U h).isQuotientMap.continuous_iff.2 ?_
  refine (continuous_finsetSum Finset.univ fun i _ => (W.continuous_smul U).comp
    ((continuous_apply i).prodMk (continuous_const (y := W.restrict h (w i))))).congr fun a => ?_
  exact (he.lift_sum w h a).symm

theorem lift_restrict (w : ι → W.sections N) {U' : Opens S.space} (h : U ≤ U') (h' : U' ≤ N)
    (x : V.sections U') :
    he.lift w (h.trans h') (V.restrict h x) = W.restrict h (he.lift w h' x) := by
  obtain ⟨a, rfl⟩ := he.exists_eq_sum h' x
  simp only [map_sum, map_smul, V.restrict_smul, W.restrict_smul, V.restrict_restrict, lift_apply,
    W.restrict_restrict]

theorem lift_parity {w : ι → W.sections N} (hw : ∀ i, W.parity N (w i) = w i) (h : U ≤ N)
    (x : V.sections U) : he.lift w h (V.parity U x) = W.parity U (he.lift w h x) := by
  obtain ⟨a, rfl⟩ := he.exists_eq_sum h x
  simp only [map_sum, map_smul, V.parity_smul, W.parity_smul, ← V.restrict_parity, he.1, lift_apply,
    ← W.restrict_parity, hw]

include he in
/-- Linear maps that agree on a frame are equal. -/
theorem hom_ext (h : U ≤ N) {l l' : V.sections U →ₗ[S.functions U] W.sections U}
    (hl : ∀ i, l (V.restrict h (e i)) = l' (V.restrict h (e i))) : l = l' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, rfl⟩ := he.exists_eq_sum h x
  simp only [map_sum, map_smul, hl]

end IsFrame

/-- Let a relation `R` between the sections of `V` and `W` be stable under restriction and relate,
near every parameter, the combinations of a frame of `V` only to those of even sections of `W`.
Then it is given by a unique map of families. -/
theorem existsUnique_hom_of_frames (R : ∀ U, V.sections U → W.sections U → Prop)
    (hR : ∀ {U U'} (h : U ≤ U') {x y}, R U' x y → R U (V.restrict h x) (W.restrict h y))
    (hS : ∀ s : S.space, ∃ (N : Opens S.space) (ι : Type) (_ : Fintype ι) (e : ι → V.sections N)
      (w : ι → W.sections N), s ∈ N ∧ V.IsFrame e ∧ (∀ i, W.parity N (w i) = w i) ∧
        (∀ i, R N (e i) (w i)) ∧ ∀ U (h : U ≤ N) (a : ι → S.functions U) y,
          R U (∑ i, a i • V.restrict h (e i)) y → y = ∑ i, a i • W.restrict h (w i)) :
    ∃! L : Hom (.id S) V W, ∀ U x y, R U x y → L.app U x = y := by
  choose N ι _ e w hN he hw hew hRw using hS
  have hl : ∀ s U (h : U ≤ N s) x y, R U x y → (he s).lift (w s) h x = y := by
    intro s U h x y hxy
    obtain ⟨a, rfl⟩ := (he s).exists_eq_sum h x
    rw [(he s).lift_sum, hRw s U h a y hxy]
  have hst : ∀ s t U (h : U ≤ N s) (h' : U ≤ N t), (he s).lift (w s) h = (he t).lift (w t) h' :=
    fun s t U h h' => (he s).hom_ext h fun i =>
      ((he s).lift_apply (w s) h i).trans (hl t U h' _ _ (hR h (hew s i))).symm
  obtain ⟨L, hL, hu⟩ := existsUnique_hom (V := V) (W := W) (P := fun U => ∃ s, U ≤ N s)
    (fun h ⟨s, hs⟩ => ⟨s, h.trans hs⟩) (fun s => ⟨N s, hN s, s, le_rfl⟩)
    (fun U h => (he h.choose).lift (w _) h.choose_spec)
    (fun U h => (he h.choose).continuous_lift (w _) h.choose_spec)
    (fun {U U'} h h' x => by
      rw [← (he h'.choose).lift_restrict]
      exact DFunLike.congr_fun (hst _ _ U _ _) _)
    (fun U h => (he h.choose).lift_parity (hw _) h.choose_spec)
  refine ⟨L, fun U x y hxy => ?_, fun L' hL' => hu L' fun U h => ?_⟩
  · refine ((W.existsUnique_glue (O := fun s => U ⊓ N s) (fun _ => inf_le_left)
      (fun s hs => ⟨s, hs, hN s⟩) (fun s => W.restrict inf_le_left y) fun s t => by
        rw [W.restrict_restrict, W.restrict_restrict]).unique (fun s => ?_) fun s => rfl)
    exact (L.app_restrict _ x).symm.trans ((DFunLike.congr_fun (hL _ ⟨s, inf_le_right⟩) _).trans
      (hl _ _ _ _ _ (hR _ hxy)))
  · exact (he _).hom_ext h.choose_spec fun i => (hL' U _ _ (hR _ (hew _ i))).trans
      ((he _).lift_apply _ _ i).symm

theorem BaseChange.restrict_app_sum {f : CSManifold.Hom T S} {W : ModuleSheaf T}
    (φ : BaseChange f V W) {U : Opens S.space} {U' : Opens T.space} (h : U ≤ N)
    (h' : U' ≤ Opens.comap f.toContinuousMap U) (e : ι → V.sections N) (c : ι → S.functions U) :
    W.restrict h' (φ.app U (∑ i, c i • V.restrict h (e i))) =
      ∑ i, T.restrict h' (f.pullback U (c i)) •
        W.restrict (h'.trans (OrderHomClass.mono _ h)) (φ.app N (e i)) := by
  simp only [map_sum, φ.app_smul, φ.natural, W.restrict_smul, W.restrict_restrict]

/-- A map over `f : T → S` that sends local frames to local frames is a pullback. -/
theorem BaseChange.isPullback_of_frames {f : CSManifold.Hom T S} {W : ModuleSheaf T}
    (φ : BaseChange f V W) (hφ : ∀ t : T.space, ∃ (N : Opens S.space) (ι : Type) (_ : Fintype ι)
      (e : ι → V.sections N), f t ∈ N ∧ V.IsFrame e ∧ W.IsFrame fun i => φ.app N (e i)) :
    φ.IsPullback := by
  intro W' ψ
  have key := existsUnique_hom_of_frames (V := W) (W := W') (fun U' x y =>
      ∃ (U : Opens S.space) (h : U' ≤ Opens.comap f.toContinuousMap U) (v : V.sections U),
        W.restrict h (φ.app U v) = x ∧ W'.restrict h (ψ.app U v) = y) ?_ fun t => ?_
  · obtain ⟨L, hL, hu⟩ := key
    refine ⟨L, fun U v => hL _ _ _ ⟨U, le_rfl, v, W.restrict_refl _ _, W'.restrict_refl _ _⟩,
      fun L' hL' => hu L' ?_⟩
    rintro U' _ _ ⟨U, h, v, rfl, rfl⟩
    rw [L'.app_restrict, hL']
  · rintro U U' h _ _ ⟨O, h', v, rfl, rfl⟩
    exact ⟨O, h.trans h', v, (W.restrict_restrict _ _ _).symm, (W'.restrict_restrict _ _ _).symm⟩
  · obtain ⟨N, ι, _, e, ht, he, hW⟩ := hφ t
    refine ⟨_, ι, _, _, fun i => ψ.app N (e i), ht, hW, fun i => ?_, fun i =>
      ⟨N, le_rfl, e i, W.restrict_refl _ _, W'.restrict_refl _ _⟩, ?_⟩
    · rw [← ψ.app_parity, he.1]
    · rintro U' hU' a _ ⟨U, h, v, hv, rfl⟩
      have h' : U' ≤ Opens.comap f.toContinuousMap (U ⊓ N) := le_inf h hU'
      obtain ⟨c, hc⟩ := he.exists_eq_sum inf_le_right (V.restrict (inf_le_left : U ⊓ N ≤ U) v)
      have hφv := φ.restrict_app_sum inf_le_right h' e c
      have hψv := ψ.restrict_app_sum inf_le_right h' e c
      rw [← hc, φ.natural, W.restrict_restrict, hv] at hφv
      rw [← hc, ψ.natural, W'.restrict_restrict] at hψv
      rw [hψv, hW.eq_of_sum_eq hU' hφv]

theorem Bilinear.app_sum_sum (b : Bilinear V V' W) {e : ι → V.sections N}
    (he : ∀ i, V.parity N (e i) = e i) {e' : κ → V'.sections N} (p : μ ↪ ι × κ)
    (hp : ∀ q ∉ range p, b.app N (e q.1) (e' q.2) = 0) {U : Opens S.space} (h : U ≤ N)
    (c : ι → S.functions U) (d : κ → S.functions U) :
    b.app U (∑ i, c i • V.restrict h (e i)) (∑ j, d j • V'.restrict h (e' j)) =
      ∑ k, (c (p k).1 * d (p k).2) • W.restrict h (b.app N (e (p k).1) (e' (p k).2)) := by
  have he' : ∀ i, V.parity U (V.restrict h (e i)) = V.restrict h (e i) := fun i => by
    rw [← V.restrict_parity, he]
  rw [Fintype.sum_of_injective p p.injective _ (fun q => (c q.1 * d q.2) •
    W.restrict h (b.app N (e q.1) (e' q.2))) (fun q hq => by rw [hp q hq, map_zero, smul_zero])
      fun k => rfl]
  simp only [map_sum, LinearMap.sum_apply, b.app_smul_left, b.app_smul_right (he' _), smul_smul,
    Fintype.sum_prod_type, b.natural]
  exact Finset.sum_comm

/-- Let the products of two local frames that do not vanish form a frame.  Then a bilinear map for
which the same products vanish factors through the product. -/
theorem Bilinear.existsUnique_hom_of_frames (m : Bilinear V V' W) {W' : ModuleSheaf S}
    (b : Bilinear V V' W') (h : ∀ s : S.space, ∃ (N : Opens S.space) (ι κ μ : Type) (_ : Fintype ι)
      (_ : Fintype κ) (_ : Fintype μ) (e : ι → V.sections N) (e' : κ → V'.sections N)
      (p : μ ↪ ι × κ), s ∈ N ∧ V.IsFrame e ∧ V'.IsFrame e' ∧
        (W.IsFrame fun k => m.app N (e (p k).1) (e' (p k).2)) ∧
          ∀ q ∉ range p, m.app N (e q.1) (e' q.2) = 0 ∧ b.app N (e q.1) (e' q.2) = 0) :
    ∃! L : Hom (.id S) W W', ∀ U x y, L.app U (m.app U x y) = b.app U x y := by
  have key := ModuleSheaf.existsUnique_hom_of_frames (V := W) (W := W')
    (fun U z z' => ∃ x y, m.app U x y = z ∧ b.app U x y = z') ?_ fun s => ?_
  · obtain ⟨L, hL, hu⟩ := key
    refine ⟨L, fun U x y => hL _ _ _ ⟨x, y, rfl, rfl⟩, fun L' hL' => hu L' ?_⟩
    rintro U _ _ ⟨x, y, rfl, rfl⟩
    exact hL' U x y
  · rintro U U' h' _ _ ⟨x, y, rfl, rfl⟩
    exact ⟨_, _, m.natural h' x y, b.natural h' x y⟩
  · obtain ⟨N, ι, κ, μ, _, _, _, e, e', p, hs, he, he', hW, hp⟩ := h s
    refine ⟨N, μ, _, _, fun k => b.app N (e (p k).1) (e' (p k).2), hs, hW, fun k => ?_,
      fun k => ⟨_, _, rfl, rfl⟩, ?_⟩
    · rw [b.app_parity, he.1, he'.1]
    · rintro U hU a _ ⟨x, y, hxy, rfl⟩
      obtain ⟨c, rfl⟩ := he.exists_eq_sum hU x
      obtain ⟨d, rfl⟩ := he'.exists_eq_sum hU y
      rw [m.app_sum_sum he.1 p (fun q hq => (hp q hq).1)] at hxy
      rw [b.app_sum_sum he.1 p (fun q hq => (hp q hq).2), ← hW.eq_of_sum_eq hU hxy]

/-- Let `A` act on `V` from the right and on `V'` from the left.  A bilinear map for which `A` may
be moved from one argument to the other is a tensor product over `A` if the products of two local
frames are a frame, except for those that vanish since a section of `A` keeps the first factor and
annihilates the second one. -/
theorem Bilinear.isTensorOver_of_frames {A : ModuleSheaf S} (m : Bilinear V V' W)
    (r : Bilinear V A V) (l : Bilinear A V' V')
    (hm : ∀ U x a y, m.app U (r.app U x a) y = m.app U x (l.app U a y))
    (h : ∀ s : S.space, ∃ (N : Opens S.space) (ι κ μ : Type) (_ : Fintype ι)
      (_ : Fintype κ) (_ : Fintype μ) (e : ι → V.sections N) (e' : κ → V'.sections N)
      (p : μ ↪ ι × κ), s ∈ N ∧ V.IsFrame e ∧ V'.IsFrame e' ∧
        (W.IsFrame fun k => m.app N (e (p k).1) (e' (p k).2)) ∧
          ∀ q ∉ range p, ∃ a, r.app N (e q.1) a = e q.1 ∧ l.app N a (e' q.2) = 0) :
    m.IsTensorOver r l := by
  refine ⟨hm, fun W' b hb => m.existsUnique_hom_of_frames b fun s => ?_⟩
  obtain ⟨N, ι, κ, μ, _, _, _, e, e', p, hs, he, he', hW, hp⟩ := h s
  refine ⟨N, ι, κ, μ, _, _, _, e, e', p, hs, he, he', hW, fun q hq => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hp q hq
  exact ⟨by rw [← ha, hm, ha', map_zero], by rw [← ha, hb, ha', map_zero]⟩

end Frame

end ModuleSheaf

end FurtherTheory

end
