import Canon.Lemmas.InfinityCat.CompactObjects.GoodDiagrams
import Canon.Lemmas.InfinityCat.DiagramPointsUnion
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices

/-!
# Small diagrams of eventually trivial left fibrations

Let `K` be `κ`-filtered, `ψ : L ⊗ K ⟶ S` a family of diagrams and `W` a left fibration over `S`.
If the values of `W` at each vertex of `L` have contractible colimit over `K`, so do its points
over the diagrams, provided `L` has fewer than `κ` cells: limits of fewer than `κ` spaces commute
with `κ`-filtered colimits (Lurie, *Higher topos theory*, Proposition 5.3.3.3).

## Main results

* `LanglandsSpectral.eventuallyTrivial_diagramPoints`: the statement.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {S K L : SSet.{u}} {ψ : L ⊗ K ⟶ S} {W : Over S}

/-- Restriction of the points over two parts of a shape. -/
private abbrev partMap {X Y : SSet.{u}} (r : Y ⟶ X) {f : X ⟶ L} {g : Y ⟶ L} (h : r ≫ f = g) :
    diagramPoints ((f ▷ K) ≫ ψ) W ⟶ diagramPoints ((g ▷ K) ≫ ψ) W :=
  diagramPointsMap r (by rw [← h, comp_whiskerRight_assoc])

/-- The diagrams of restricted points. -/
private theorem eval_partMap {X Y Z : SSet.{u}} (r : Y ⟶ X) {f : X ⟶ L} {g : Y ⟶ L}
    (h : r ≫ f = g) (x : Z ⟶ (diagramPoints ((f ▷ K) ≫ ψ) W).left) :
    diagramPointsEval (x ≫ (partMap r h).left) = (r ▷ Z) ≫ diagramPointsEval x :=
  diagramPointsEval_map _ _ _

/-- Restricted points have the same parameters. -/
private theorem partMap_hom {X Y Z : SSet.{u}} (r : Y ⟶ X) {f : X ⟶ L} {g : Y ⟶ L}
    (h : r ≫ f = g) (x : Z ⟶ (diagramPoints ((f ▷ K) ≫ ψ) W).left) :
    (x ≫ (partMap r h).left) ≫ (diagramPoints ((g ▷ K) ≫ ψ) W).hom =
      x ≫ (diagramPoints ((f ▷ K) ≫ ψ) W).hom := by
  rw [Category.assoc, Over.w]

/-- Restriction to a part of a part is restriction to it. -/
private theorem partMap_comp {X Y Y' : SSet.{u}} {r : Y ⟶ X} {r' : Y' ⟶ Y} {r'' : Y' ⟶ X}
    {f : X ⟶ L} {g : Y ⟶ L} {g' : Y' ⟶ L} (e : r' ≫ r = r'') (h : r ≫ f = g) (h' : r' ≫ g = g')
    (h'' : r'' ≫ f = g') :
    (partMap (W := W) (ψ := ψ) r h).left ≫ (partMap r' h').left = (partMap r'' h'').left := by
  refine diagramPoints_hom_ext ?_ (by simp only [Category.assoc, Over.w])
  rw [eval_partMap, ← Category.id_comp (partMap r h).left, eval_partMap,
    ← Category.id_comp (partMap r'' h'').left, eval_partMap, ← comp_whiskerRight_assoc, e]

/-- Points over an empty diagram are the parameters. -/
theorem eventuallyTrivial_diagramPoints_of_isEmpty [∀ d, IsEmpty (L.obj d)] :
    EventuallyTrivial (diagramPoints ψ W).hom (𝟙 K) := by
  have hZ : ∀ {Z Y : SSet.{u}} (f g : L ⊗ Z ⟶ Y), f = g := fun f g =>
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => isEmptyElim (α := L.obj d) x.1
  refine EventuallyTrivial.of_rlp fun n => ⟨fun {a b} sq => ⟨⟨?_⟩⟩⟩
  exact {
    l := diagramPointsLift
      { app := fun d => ↾fun x => isEmptyElim (α := L.obj d) x.1
        naturality := fun d _ _ => ConcreteCategory.hom_ext _ _ fun x =>
          isEmptyElim (α := L.obj d) x.1 } b (hZ _ _)
    fac_left := diagramPoints_hom_ext (hZ _ _) (by
      rw [Category.assoc, diagramPointsLift_hom, sq.w])
    fac_right := diagramPointsLift_hom _ _ _ }

/-- A retract over the base of an eventually trivial map is eventually trivial. -/
theorem eventuallyTrivial_of_retract {E E' F : SSet.{u}} {p : E ⟶ F} {p' : E' ⟶ F} {π : F ⟶ K}
    (s : E ⟶ E') (r : E' ⟶ E) (hsr : s ≫ r = 𝟙 _) (hs : s ≫ p' = p) (hr : r ≫ p = p')
    (h : EventuallyTrivial p' π) : EventuallyTrivial p π := fun n k u v hu hv => by
  obtain ⟨k', e, H, U, hH, hH₀, hU, hU₀, w, hwi, hw⟩ :=
    h n k (u ≫ s) v (by rw [Category.assoc, hs, hu]) hv
  exact ⟨k', e, H, U ≫ r, hH, hH₀, by rw [Category.assoc, hr, hU],
    by rw [reassoc_of% hU₀, hsr, Category.comp_id], w ≫ r, by rw [reassoc_of% hwi],
    by rw [Category.assoc, hr, hw]⟩

variable [Quasicategory K]

/-- A shape is good if a part of it is and restriction to that part is eventually trivial. -/
private theorem of_restrict {X Y : SSet.{u}} (hW : leftFibrations W.hom) (r : Y ⟶ X) [Mono r]
    (f : X ⟶ L) (hY : EventuallyTrivial (diagramPoints (((r ≫ f) ▷ K) ≫ ψ) W).hom (𝟙 K))
    (hr : EventuallyTrivial (partMap (W := W) (ψ := ψ) r (f := f) rfl).left
      (diagramPoints (((r ≫ f) ▷ K) ≫ ψ) W).hom) :
    EventuallyTrivial (diagramPoints ((f ▷ K) ≫ ψ) W).hom (𝟙 K) := by
  rw [← Over.w (partMap (W := W) (ψ := ψ) r (f := f) rfl)]
  exact EventuallyTrivial.comp (leftFibrations_diagramPointsMap hW _)
    (leftFibrations_diagramPoints hW) ((leftHornInclusions.{u}.rlp).id_mem K)
    (by rwa [Category.comp_id]) hY

/-- Restriction between good shapes is eventually trivial. -/
private theorem restrict_of_good {X Y : SSet.{u}} (hW : leftFibrations W.hom) (r : Y ⟶ X)
    [Mono r] (f : X ⟶ L) (hX : EventuallyTrivial (diagramPoints ((f ▷ K) ≫ ψ) W).hom (𝟙 K))
    (hY : EventuallyTrivial (diagramPoints (((r ≫ f) ▷ K) ≫ ψ) W).hom (𝟙 K)) :
    EventuallyTrivial (partMap (W := W) (ψ := ψ) r (f := f) rfl).left
      (diagramPoints (((r ≫ f) ▷ K) ≫ ψ) W).hom :=
  EventuallyTrivial.of_comp (leftFibrations_diagramPointsMap hW _)
    (leftFibrations_diagramPoints hW) (by rwa [Over.w]) hY

/-- A shape is good if an isomorphic one is. -/
private theorem of_isIso {X Y : SSet.{u}} (hW : leftFibrations W.hom) (r : Y ⟶ X) [IsIso r]
    (f : X ⟶ L) (hY : EventuallyTrivial (diagramPoints (((r ≫ f) ▷ K) ≫ ψ) W).hom (𝟙 K)) :
    EventuallyTrivial (diagramPoints ((f ▷ K) ≫ ψ) W).hom (𝟙 K) :=
  of_restrict hW r f hY (EventuallyTrivial.of_rlp fun _ => rlp_diagramPointsMap_of_leftAnodyne hW
    (MorphismProperty.of_isIso leftAnodyne r) _ _
    (MorphismProperty.monomorphisms.infer_property _))

/-- A simplex is good when its initial vertex is. -/
private theorem simplex (hW : leftFibrations W.hom) {d : ℕ} (f : Δ[d] ⟶ L)
    (hv : EventuallyTrivial (diagramPoints ((((const (stdSimplex.obj₀Equiv.symm 0) :
      Δ[0] ⟶ Δ[d]) ≫ f) ▷ K) ≫ ψ) W).hom (𝟙 K)) :
    EventuallyTrivial (diagramPoints ((f ▷ K) ≫ ψ) W).hom (𝟙 K) :=
  have : Mono (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ (Δ[d] : SSet.{u})) :=
    ⟨fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  of_restrict hW _ f hv (EventuallyTrivial.of_rlp fun _ =>
    rlp_diagramPointsMap_of_leftAnodyne hW (InfinityCat.leftAnodyne_vertexZero d) _ _
      (MorphismProperty.monomorphisms.infer_property _))

omit [Quasicategory K] in
/-- The values at a vertex are the points over the diagram that is the vertex. -/
private theorem vertex_good (a : L _⦋0⦌) (h : EventuallyTrivial
      (pullback.snd W.hom (lift (const a) (𝟙 K) ≫ ψ)) (𝟙 K)) :
    EventuallyTrivial (diagramPoints (((const a : Δ[0] ⟶ L) ▷ K) ≫ ψ) W).hom (𝟙 K) := by
  have e : lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫
      ((const a : Δ[0] ⟶ L) ▷ K) ≫ ψ = lift (const a) (𝟙 K) ≫ ψ := by
    rw [← Category.assoc, lift_whiskerRight, comp_const]
  have sq := isPullback_diagramPointsPoint (W := W) (((const a : Δ[0] ⟶ L) ▷ K) ≫ ψ)
  rw [e] at sq
  exact eventuallyTrivial_of_retract sq.isoPullback.hom sq.isoPullback.inv sq.isoPullback.hom_inv_id
    sq.isoPullback_hom_snd sq.isoPullback_inv_snd h

variable {κ : Cardinal.{w}}

/-- Attaching fewer than `κ` good cells along good boundaries to a good shape gives a good one. -/
private theorem family (hK : SSet.IsCardinalFiltered κ K) (hκ : κ.IsRegular)
    (hW : leftFibrations W.hom) {ι : Type u} (hι : HasCardinalLT ι κ) {A B : ι → SSet.{u}}
    {j : ∀ c, A c ⟶ B c} [∀ c, Mono (j c)] {N₀ N₁ : SSet.{u}} {t : ∐ A ⟶ N₀} {r : N₀ ⟶ N₁}
    [Mono r] {b : ∐ B ⟶ N₁} (sq : IsPushout t (Limits.Sigma.map j) r b) (f : N₁ ⟶ L)
    (h₀ : EventuallyTrivial (diagramPoints (((r ≫ f) ▷ K) ≫ ψ) W).hom (𝟙 K))
    (hB : ∀ c, EventuallyTrivial (diagramPoints (((Sigma.ι B c ≫ b ≫ f) ▷ K) ≫ ψ) W).hom (𝟙 K))
    (hA : ∀ c, EventuallyTrivial
      (diagramPoints (((j c ≫ Sigma.ι B c ≫ b ≫ f) ▷ K) ≫ ψ) W).hom (𝟙 K)) :
    EventuallyTrivial (diagramPoints ((f ▷ K) ≫ ψ) W).hom (𝟙 K) := by
  let ρ := fun c => partMap (W := W) (ψ := ψ) (Sigma.ι A c ≫ t) (f := r ≫ f)
    (g := j c ≫ Sigma.ι B c ≫ b ≫ f) (by rw [Category.assoc, sq.w_assoc, Sigma.ι_map_assoc])
  let τ := fun c => partMap (W := W) (ψ := ψ) (Sigma.ι B c ≫ b) (f := f)
    (g := Sigma.ι B c ≫ b ≫ f) (Category.assoc _ _ _)
  refine of_restrict hW r f h₀ (EventuallyTrivial.of_family hK hκ (ι := ι) hι
    (fun c => (partMap (W := W) (ψ := ψ) (j c) (f := Sigma.ι B c ≫ b ≫ f) rfl).left)
    (fun c => (diagramPoints _ W).hom) (fun c => (ρ c).left) (fun c => (τ c).left)
    (fun c => Over.w _) (fun c => ?_) ?_ ?_ (leftFibrations_diagramPointsMap hW _)
    (leftFibrations_diagramPoints hW) (fun c => leftFibrations_diagramPointsMap hW _)
    (fun c => leftFibrations_diagramPoints hW)
    fun c => restrict_of_good hW _ _ (hB c) (hA c))
  · exact (partMap_comp (r'' := j c ≫ Sigma.ι B c ≫ b) rfl _ rfl
      (by simp only [Category.assoc])).trans
      (partMap_comp (by rw [Category.assoc, sq.w, Sigma.ι_map_assoc]) rfl _ _).symm
  · intro Z a g hg
    let R := tensorRight Z
    have hcA := isColimitOfPreserves R (coproductIsCoproduct A)
    have hcB := isColimitOfPreserves R (coproductIsCoproduct B)
    let Gb : R.obj (∐ B) ⟶ W.left :=
      hcB.desc ⟨W.left, Discrete.natTrans fun c => diagramPointsEval (g c.as)⟩
    have hGb : ∀ c, R.map (Sigma.ι B c) ≫ Gb = diagramPointsEval (g c) := fun c => hcB.fac _ ⟨c⟩
    let U : N₁ ⊗ Z ⟶ W.left := (sq.map R).desc (diagramPointsEval a) Gb
      (hcA.hom_ext fun ⟨c⟩ => by
        have h' := congrArg diagramPointsEval (hg c)
        rw [eval_partMap, eval_partMap] at h'
        change R.map (Sigma.ι A c) ≫ R.map t ≫ _ =
          R.map (Sigma.ι A c) ≫ R.map (Limits.Sigma.map j) ≫ Gb
        rw [← R.map_comp_assoc, ← R.map_comp_assoc, Sigma.ι_map, R.map_comp_assoc (j c), hGb]
        exact h'.symm)
    have hUr : (r ▷ Z) ≫ U = diagramPointsEval a := (sq.map R).inl_desc _ _ _
    have hUb : ∀ c, ((Sigma.ι B c ≫ b) ▷ Z) ≫ U = diagramPointsEval (g c) := fun c => by
      change R.map (Sigma.ι B c ≫ b) ≫ U = _
      rw [R.map_comp_assoc, (sq.map R).inr_desc, hGb]
    have hgb : ∀ c, g c ≫ (diagramPoints _ W).hom = a ≫ (diagramPoints _ W).hom := fun c =>
      (partMap_hom (j c) rfl (g c)).symm.trans
        ((congrArg (· ≫ (diagramPoints _ W).hom) (hg c)).trans
        ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (Over.w (ρ c)))))
    refine ⟨diagramPointsLift U (a ≫ (diagramPoints _ W).hom) ((sq.map R).hom_ext ?_
      (hcB.hom_ext fun ⟨c⟩ => ?_)), diagramPoints_hom_ext ?_ ?_, fun c =>
        diagramPoints_hom_ext ?_ ?_⟩
    · change (r ▷ Z) ≫ U ≫ W.hom = (r ▷ Z) ≫ _
      rw [reassoc_of% hUr, diagramPointsEval_comp]
      simp only [comp_whiskerRight, Category.assoc, whisker_exchange_assoc]
    · change (Sigma.ι B c ▷ Z) ≫ (b ▷ Z) ≫ U ≫ W.hom = (Sigma.ι B c ▷ Z) ≫ (b ▷ Z) ≫ _
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, reassoc_of% (hUb c),
        diagramPointsEval_comp, hgb]
      simp only [comp_whiskerRight, Category.assoc, whisker_exchange_assoc]
    · rw [eval_partMap, diagramPointsEval_lift, hUr]
    · rw [partMap_hom, diagramPointsLift_hom]
    · rw [eval_partMap, diagramPointsEval_lift, hUb]
    · rw [partMap_hom, diagramPointsLift_hom, hgb]
  · intro Z x y hxy hc
    have hcB := isColimitOfPreserves (tensorRight Z) (coproductIsCoproduct B)
    refine diagramPoints_hom_ext ((sq.map (tensorRight Z)).hom_ext ?_
      (hcB.hom_ext fun ⟨c⟩ => ?_)) ?_
    · have h := congrArg diagramPointsEval hxy
      rwa [eval_partMap, eval_partMap] at h
    · have h := congrArg diagramPointsEval (hc c)
      rw [eval_partMap, eval_partMap, comp_whiskerRight_assoc, comp_whiskerRight_assoc] at h
      exact h
    · rw [← partMap_hom r rfl x, hxy, partMap_hom]

/-- The union of a sequence of good shapes is good, when `κ` is uncountable. -/
private theorem tower (hK : SSet.IsCardinalFiltered κ K) (hκ : κ.IsRegular)
    (hκ₀ : Cardinal.aleph0 < κ) (hW : leftFibrations W.hom) {N : ℕ → SSet.{u}} {X : SSet.{u}}
    (g : ∀ m, N m ⟶ N (m + 1)) (i : ∀ m, N m ⟶ X) [∀ m, Mono (g m)] [∀ m, Mono (i m)]
    (hg : ∀ m, g m ≫ i (m + 1) = i m)
    (hex : ∀ {Z V : SSet.{u}} (a : ∀ m, N m ⊗ Z ⟶ V),
      (∀ m, (g m ▷ Z) ≫ a (m + 1) = a m) → ∃ U : X ⊗ Z ⟶ V, ∀ m, (i m ▷ Z) ≫ U = a m)
    (hext : ∀ {Z V : SSet.{u}} (U U' : X ⊗ Z ⟶ V),
      (∀ m, (i m ▷ Z) ≫ U = (i m ▷ Z) ≫ U') → U = U')
    (f : X ⟶ L)
    (h : ∀ m, EventuallyTrivial (diagramPoints (((i m ≫ f) ▷ K) ≫ ψ) W).hom (𝟙 K)) :
    EventuallyTrivial (diagramPoints ((f ▷ K) ≫ ψ) W).hom (𝟙 K) := by
  have hgf : ∀ m, g m ≫ i (m + 1) ≫ f = i m ≫ f := fun m => by
    rw [← Category.assoc, hg]
  refine of_restrict hW (i 0) f (h 0) (EventuallyTrivial.of_tower
    (L := (diagramPoints ((f ▷ K) ≫ ψ) W).left)
    (E := fun m => (diagramPoints (((i m ≫ f) ▷ K) ≫ ψ) W).left) hK hκ hκ₀
    (fun m => (partMap (W := W) (ψ := ψ) (g m) (hgf m)).left) (fun m => (diagramPoints _ W).hom)
    (fun m => Over.w _) (fun m => (partMap (W := W) (ψ := ψ) (i m) rfl).left)
    (fun m => partMap_comp (hg m) rfl _ rfl) (fun {Z} a ha => ?_) (fun {Z} x y e => ?_)
    (fun m => leftFibrations_diagramPointsMap hW _)
    (fun m => leftFibrations_diagramPointsMap hW _)
    (fun m => leftFibrations_diagramPoints hW)
    (fun m => EventuallyTrivial.of_comp (leftFibrations_diagramPointsMap hW _)
      (leftFibrations_diagramPoints hW) (by rw [Over.w]; exact h (m + 1)) (h m)))
  · have hp : ∀ m, a m ≫ (diagramPoints _ W).hom = a 0 ≫ (diagramPoints _ W).hom := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [← ih, ← ha m, partMap_hom]
    obtain ⟨U, hU⟩ := hex (fun m => diagramPointsEval (a m))
      fun m => (eval_partMap (g m) (hgf m) (a (m + 1))).symm.trans (congrArg _ (ha m))
    refine ⟨diagramPointsLift U (a 0 ≫ (diagramPoints _ W).hom) (hext _ _ fun m => ?_),
      fun m => diagramPoints_hom_ext ?_ ?_⟩
    · rw [reassoc_of% (hU m), diagramPointsEval_comp, hp]
      simp only [comp_whiskerRight, Category.assoc, whisker_exchange_assoc]
    · rw [eval_partMap, diagramPointsEval_lift, hU]
    · rw [partMap_hom, diagramPointsLift_hom]
      exact (hp m).symm
  · refine diagramPoints_hom_ext (hext _ _ fun m => ?_) ?_
    · have h₁ := congrArg diagramPointsEval (e m)
      rwa [eval_partMap, eval_partMap] at h₁
    · exact (partMap_hom (i 0) rfl x).symm.trans
        ((congrArg (· ≫ (diagramPoints _ W).hom) (e 0)).trans (partMap_hom (i 0) rfl y))

open InfinityCat.IsGoodDiagram (stage stage_eq_top)

/-- The skeleta are good when the vertices are. -/
private theorem stage_good (hK : SSet.IsCardinalFiltered κ K) (hκ : κ.IsRegular)
    (hW : leftFibrations W.hom) (d : ℕ) : ∀ {X : SSet.{u}} (q : X ⟶ L),
      (∀ a : X _⦋0⦌, EventuallyTrivial
        (diagramPoints ((((const a : Δ[0] ⟶ X) ≫ q) ▷ K) ≫ ψ) W).hom (𝟙 K)) →
      (∀ n, HasCardinalLT (X.nonDegenerate n) κ) →
      EventuallyTrivial (diagramPoints ((((stage X d).ι ≫ q) ▷ K) ≫ ψ) W).hom (𝟙 K) := by
  induction d with
  | zero =>
    intro X q _ _
    have : ∀ m, IsEmpty ((stage X 0 : SSet.{u}).obj m) := fun m => ⟨fun x => by
      obtain ⟨x, hx⟩ := x
      rw [stage, skeletonOfMono_zero] at hx
      obtain ⟨⟨y, hy⟩, -⟩ := hx
      exact hy.elim⟩
    exact eventuallyTrivial_diagramPoints_of_isEmpty
  | succ d ih =>
    intro X q hv hX
    have hvq : ∀ {Y : SSet.{u}} (f : Y ⟶ X) (a : Y _⦋0⦌), EventuallyTrivial
        (diagramPoints ((((const a : Δ[0] ⟶ Y) ≫ f ≫ q) ▷ K) ≫ ψ) W).hom (𝟙 K) := fun f a => by
      rw [← Category.assoc, const_comp]
      exact hv _
    have hbd : ∀ f : (∂Δ[d] : SSet.{u}) ⟶ X,
        EventuallyTrivial (diagramPoints (((f ≫ q) ▷ K) ≫ ψ) W).hom (𝟙 K) := fun f => by
      have htop : stage (∂Δ[d] : SSet.{u}) d = ⊤ := stage_eq_top fun n ⟨y, hy⟩ =>
        dim_lt_of_nonDegenerate (X := (∂Δ[d] : SSet.{u})) ⟨y, hy⟩ d
      have : IsIso (stage (∂Δ[d] : SSet.{u}) d).ι := by
        rw [htop]
        exact (Subcomplex.topIso _).isIso_hom
      exact of_isIso hW (stage (∂Δ[d] : SSet.{u}) d).ι _
        (ih (f ≫ q) (hvq f) fun n => hasCardinalLT_of_finite _ κ hκ.aleph0_le)
    let i := (⊥ : X.Subcomplex).ι
    have : Mono (relativeCellComplexOfMono.r i d) :=
      inferInstanceAs (Mono (Subcomplex.homOfLE ((skeletonOfMono i).monotone d.le_succ)))
    refine family hK hκ hW ((hX d).of_injective (fun c => ⟨c.simplex, c.nonDegenerate⟩)
      fun c c' h => relativeCellComplexOfMono.Cell.ext (congrArg Subtype.val h))
      (relativeCellComplexOfMono.isPushout i d) ((stage X (d + 1)).ι ≫ q) ?_
      (fun c => simplex hW _ ?_) fun c => ?_
    · rw [show relativeCellComplexOfMono.r i d ≫ (stage X (d + 1)).ι ≫ q = (stage X d).ι ≫ q by
        rw [← Category.assoc]; rfl]
      exact ih q hv hX
    · rw [show (Sigma.ι _ c ≫ relativeCellComplexOfMono.b i d ≫ (stage X (d + 1)).ι ≫ q) =
        ((Sigma.ι _ c ≫ relativeCellComplexOfMono.b i d) ≫ (stage X (d + 1)).ι) ≫ q by
          simp only [Category.assoc]]
      exact hvq _ _
    · rw [show ∂Δ[d].ι ≫ Sigma.ι (fun _ => (Δ[d] : SSet.{u})) c ≫
          relativeCellComplexOfMono.b i d ≫ (stage X (d + 1)).ι ≫ q =
        (∂Δ[d].ι ≫ (Sigma.ι (fun _ => (Δ[d] : SSet.{u})) c ≫ relativeCellComplexOfMono.b i d) ≫
          (stage X (d + 1)).ι) ≫ q by simp only [Category.assoc]]
      exact hbd _

/-- **Limits over fewer than `κ` cells commute with `κ`-filtered colimits**: points over small
diagrams have contractible colimit when the values at the vertices do. -/
theorem eventuallyTrivial_diagramPoints (hK : SSet.IsCardinalFiltered κ K) (hκ : κ.IsRegular)
    (hW : leftFibrations W.hom) (hL : HasCardinalLT (Σ n, L.nonDegenerate n) κ)
    (hv : ∀ a : L _⦋0⦌, EventuallyTrivial (pullback.snd W.hom (lift (const a) (𝟙 K) ≫ ψ)) (𝟙 K)) :
    EventuallyTrivial (diagramPoints ψ W).hom (𝟙 K) := by
  suffices EventuallyTrivial (diagramPoints ((𝟙 L ▷ K) ≫ ψ) W).hom (𝟙 K) by
    rwa [id_whiskerRight, Category.id_comp] at this
  have hL' : ∀ n, HasCardinalLT (L.nonDegenerate n) κ := fun n =>
    hL.of_injective (fun x => (⟨n, x⟩ : Σ n, L.nonDegenerate n)) fun a b h => by simpa using h
  have hstage := fun d => stage_good (ψ := ψ) hK hκ hW d (𝟙 L)
    (fun a => by rw [Category.comp_id]; exact vertex_good a (hv a)) hL'
  obtain hκ₀ | hκ₀ := hκ.aleph0_le.eq_or_lt
  · have : Finite (Σ n, L.nonDegenerate n) := (hasCardinalLT_aleph0_iff _).1 (by rwa [hκ₀])
    obtain ⟨d, hd⟩ := (Set.finite_range fun s : Σ n, L.nonDegenerate n => s.1).bddAbove
    have htop : stage L (d + 1) = ⊤ := stage_eq_top fun n ⟨x, hx⟩ =>
      Nat.lt_succ_of_le (hd ⟨⟨n, x, hx⟩, rfl⟩)
    have : IsIso (stage L (d + 1)).ι := by
      rw [htop]
      exact (Subcomplex.topIso L).isIso_hom
    exact of_isIso hW (stage L (d + 1)).ι _ (hstage (d + 1))
  · let R := relativeCellComplexOfMono (⊥ : L.Subcomplex).ι
    refine tower hK hκ hκ₀ hW
      (fun m => Subcomplex.homOfLE ((skeletonOfMono (⊥ : L.Subcomplex).ι).monotone m.le_succ))
      (fun m => (stage L m).ι) (fun m => Subcomplex.homOfLE_ι _)
      (fun {Z V} a ha => ?_) (fun {Z V} U U' h => ?_) (𝟙 L) hstage
    · let s : Cocone (R.F ⋙ tensorRight Z) := ⟨V, NatTrans.ofSequence (app := fun m => a m)
        fun m => (ha m).trans (Category.comp_id _).symm⟩
      exact ⟨(isColimitOfPreserves (tensorRight Z) R.isColimit).desc s,
        fun m => (isColimitOfPreserves (tensorRight Z) R.isColimit).fac s m⟩
    · exact (isColimitOfPreserves (tensorRight Z) R.isColimit).hom_ext h

end LanglandsSpectral
