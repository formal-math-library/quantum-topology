import Canon.InfinityCat.ClassifyingDiagram
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.CoherentQuasiHorn
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.Straightening.MarkedMapping

/-!
# The left fibration underlying a coCartesian fibration

The simplices of a coCartesian fibration all of whose edges are coCartesian form a coCartesian
fibration over the same base, in which every edge is coCartesian.

See more: Lurie, *Higher topos theory*, Corollary 2.4.2.5.

## Main results

* `InfinityCat.Straightening.leftPart`: the underlying left fibration.
* `InfinityCat.Straightening.isCoCartesianFibration_leftPart`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialCategory
open Opposite Limits

namespace InfinityCat.Straightening

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- The simplices all of whose edges are coCartesian. -/
def leftPart (p : X ⟶ S) : X.Subcomplex where
  obj n := {x | ∀ e : ⦋1⦌ ⟶ n.unop, IsCoCartesianEdge p (X.map e.op x)}
  map {n m} f x hx e := by
    have h := hx (e ≫ f.unop)
    rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at h

/-- An edge of the left part is coCartesian in the whole. -/
theorem isCoCartesianEdge_of_mem {e : X _⦋1⦌} (he : e ∈ (leftPart p).obj (op ⦋1⦌)) :
    IsCoCartesianEdge p e := by
  have h := he (𝟙 _)
  rwa [op_id, Functor.map_id_apply] at h

/-- A coCartesian edge lies in the left part. -/
theorem mem_leftPart_edge (hp : IsCoCartesianFibration p) {e : X _⦋1⦌}
    (he : IsCoCartesianEdge p e) : e ∈ (leftPart p).obj (op ⦋1⦌) := by
  intro g
  by_cases hg : g.toOrderHom 0 = g.toOrderHom 1
  · obtain ⟨v, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective' g 0 hg
    rw [op_comp, Functor.map_comp_apply]
    exact isCoCartesianEdge_degenerateEdge hp _
  · obtain rfl : g = 𝟙 _ := by
      have key : ∀ a b : Fin 2, a ≤ b → a ≠ b → a = 0 ∧ b = 1 := by decide
      have h := key _ _ (g.toOrderHom.monotone (Fin.zero_le 1)) hg
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
      fin_cases x
      exacts [h.1, h.2]
    rwa [op_id, Functor.map_id_apply]

/-- A simplex that extends a horn of the left part, not at the last vertex, lies in the left
part. -/
theorem mem_leftPart_of_horn (hp : IsCoCartesianFibration p) {n : ℕ} {i : Fin (n + 3)}
    (hi : i ≠ Fin.last (n + 2)) (t : (Λ[n + 2, i] : SSet.{u}) ⟶ (leftPart p : SSet.{u}))
    (σ : Δ[n + 2] ⟶ X) (hσ : Λ[n + 2, i].ι ≫ σ = t ≫ (leftPart p).ι) :
    SSet.yonedaEquiv σ ∈ (leftPart p).obj (op ⦋n + 2⦌) := by
  have hface : ∀ j, j ≠ i → ∀ e' : ⦋1⦌ ⟶ ⦋n + 1⦌,
      IsCoCartesianEdge p (X.map (e' ≫ SimplexCategory.δ j).op (SSet.yonedaEquiv σ)) := by
    intro j hj e'
    have h : IsCoCartesianEdge p (X.map e'.op ((leftPart p).ι.app _
        (SSet.yonedaEquiv (horn.ι i j hj ≫ t)))) := (SSet.yonedaEquiv (horn.ι i j hj ≫ t)).2 e'
    rw [← SSet.yonedaEquiv_comp, Category.assoc, ← hσ, ← Category.assoc, horn.ι_ι] at h
    rw [op_comp, Functor.map_comp_apply]
    exact (congrArg (X.map e'.op)
      (SSet.yonedaEquiv_naturality (SimplexCategory.δ j) σ)).symm ▸ h
  intro e
  by_cases h : ∃ j, j ≠ i ∧ j ≠ e.toOrderHom 0 ∧ j ≠ e.toOrderHom 1
  · obtain ⟨j, hj, h0, h1⟩ := h
    obtain ⟨e', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' e j fun x => by
      fin_cases x <;> first | exact h0.symm | exact h1.symm
    exact hface j hj e'
  · push Not at h
    obtain rfl : n = 0 := by
      by_contra hn
      have : ∃ j : Fin (n + 3), j ∉ ({i, e.toOrderHom 0, e.toOrderHom 1} : Finset (Fin (n + 3))) :=
        Finset.exists_mem_notMem_of_card_lt_card (s := ({i, e.toOrderHom 0, e.toOrderHom 1} :
          Finset (Fin (n + 3)))) (t := Finset.univ) ((Finset.card_le_three).trans_lt (by
            simp only [Finset.card_univ, Fintype.card_fin]
            omega)) |>.imp fun _ h => h.2
      obtain ⟨j, hj⟩ := this
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hj.2.2 (h j hj.1 hj.2.1)
    have he : e = SimplexCategory.δ i := by
      have key : ∀ (i a b : Fin 3), a ≤ b → (∀ j, j ≠ i → j ≠ a → j = b) →
          ∀ x : Fin 2, (![a, b] x : Fin 3) = i.succAbove x := by decide
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
      have k := key i (e.toOrderHom 0) (e.toOrderHom 1) (e.toOrderHom.monotone (Fin.zero_le 1)) h x
      fin_cases x <;> exact k
    subst he
    have hd : ∀ j, j ≠ i → IsCoCartesianEdge p (X.δ j (SSet.yonedaEquiv σ)) := fun j hj => by
      have := hface j hj (𝟙 _)
      rwa [Category.id_comp] at this
    have key' : ∀ i : Fin 3, i ≠ Fin.last 2 → i = 0 ∨ i = 1 := by decide
    obtain rfl | rfl := key' i hi
    · exact isCoCartesianEdge_second hp _ (hd 2 (by decide)) (hd 1 (by decide))
    · exact isCoCartesianEdge_long hp _ (hd 2 (by decide)) (hd 0 (by decide))

/-- A filler of a horn of the left part, not at the last vertex, is one in the left part. -/
theorem exists_fill_leftPart (hp : IsCoCartesianFibration p) {n : ℕ} {i : Fin (n + 3)}
    (hi : i ≠ Fin.last (n + 2)) (t : (Λ[n + 2, i] : SSet.{u}) ⟶ (leftPart p : SSet.{u}))
    (σ : Δ[n + 2] ⟶ X) (hσ : Λ[n + 2, i].ι ≫ σ = t ≫ (leftPart p).ι) :
    ∃ σ' : Δ[n + 2] ⟶ (leftPart p : SSet.{u}), Λ[n + 2, i].ι ≫ σ' = t ∧
      σ' ≫ (leftPart p).ι = σ := by
  let s : (leftPart p : SSet.{u}) _⦋n + 2⦌ := ⟨_, mem_leftPart_of_horn hp hi t σ hσ⟩
  have h : SSet.yonedaEquiv.symm s ≫ (leftPart p).ι = σ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    exact congrArg ((leftPart p).ι.app _) (Equiv.apply_symm_apply _ _)
  exact ⟨_, (cancel_mono (leftPart p).ι).1 (by rw [Category.assoc, h, hσ]), h⟩

/-- Every edge of the left part is coCartesian over the base. -/
theorem isCoCartesianEdge_leftPart (hp : IsCoCartesianFibration p)
    (e : (leftPart p : SSet.{u}) _⦋1⦌) : IsCoCartesianEdge ((leftPart p).ι ≫ p) e := by
  intro n σ₀ τ w hd
  obtain ⟨σ, hσ, hσp⟩ := isCoCartesianEdge_of_mem e.2 n (σ₀ ≫ (leftPart p).ι) τ
    (by rw [Category.assoc, w]) (congrArg ((leftPart p).ι.app _) hd)
  obtain ⟨σ', h₁, h₂⟩ := exists_fill_leftPart hp (Fin.last_pos' ).ne σ₀ σ hσ
  exact ⟨σ', h₁, by rw [← Category.assoc, h₂, hσp]⟩

/-- **The left part of a coCartesian fibration is a coCartesian fibration.** -/
theorem isCoCartesianFibration_leftPart (hp : IsCoCartesianFibration p) :
    IsCoCartesianFibration ((leftPart p).ι ≫ p) := by
  refine ⟨⟨fun _ _ _ hi => ?_⟩, fun x f hf => ?_⟩
  · induction hi with | @intro n i h0 hn => ?_
    refine ⟨fun {σ₀ τ} sq => ?_⟩
    have := hp.1
    have : HasLiftingProperty Λ[n + 2, i].ι p :=
      (mem_innerFibrations _) _ (innerHornInclusions.intro i h0 hn)
    have sq' : CommSq (σ₀ ≫ (leftPart p).ι) Λ[n + 2, i].ι p τ := ⟨by rw [Category.assoc, sq.w]⟩
    obtain ⟨σ', h₁, h₂⟩ := exists_fill_leftPart hp hn.ne σ₀ sq'.lift sq'.fac_left
    exact ⟨⟨⟨σ', h₁, by rw [← Category.assoc, h₂, sq'.fac_right]⟩⟩⟩
  · obtain ⟨e, he, hep, hc⟩ := hp.2 x.1 f hf
    exact ⟨⟨e, mem_leftPart_edge hp hc⟩, Subtype.ext he, hep, isCoCartesianEdge_leftPart hp _⟩

/-! ### Maps between left parts -/

section Maps

variable {S : SSet.{u}} {X Y : Over S}

/-- The left part of a simplicial set over the base, over the same base. -/
def overLeftPart (X : Over S) : Over S :=
  Over.mk ((leftPart X.hom).ι ≫ X.hom)

/-- The edges between maps into a left part are invertible. -/
theorem isInvertibleEdge_of_overLeftPart (hY : IsCoCartesianFibration Y.hom)
    (b : (sHom X (overLeftPart Y)) _⦋1⦌) : IsInvertibleEdge (Edge.mk' b) := by
  let M := mapMarked X.hom Set.univ (overLeftPart Y).hom
  have : KanComplex (M : SSet.{u}) := kanComplex_mapMarked (isCoCartesianFibration_leftPart hY) _
  let h : (M : SSet.{u}) _⦋1⦌ := ⟨(overSHomIsoMapOver X (overLeftPart Y)).hom.app _ b,
    fun _ _ => isCoCartesianEdge_leftPart hY _⟩
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_kanComplex (Edge.mk' h)
  have hi : IsInvertibleEdge (Edge.mk' h) := ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  exact isInvertibleEdge_of_edge_eq rfl
    (hi.map (M.ι ≫ (overSHomIsoMapOver X (overLeftPart Y)).inv))

/-- The components of an invertible edge of maps over the base are coCartesian. -/
theorem isCoCartesianEdge_component (hY : IsCoCartesianFibration Y.hom) (b : (sHom X Y) _⦋1⦌)
    (hb : IsInvertibleEdge (Edge.mk' b)) (k : X.left _⦋0⦌) :
    IsCoCartesianEdge Y.hom (b.1.app (op ⦋1⦌) (𝟙 _) (X.left.σ 0 k)) := by
  let Φ : sHom X Y ⟶ Y.left := (overSHomIsoMapOver X Y).hom ≫ lift (SSet.const k) (𝟙 _) ≫
    mapOver.ev X.hom Y.hom
  have hΦ : Φ.app _ b = b.1.app (op ⦋1⦌) (𝟙 _) (X.left.σ 0 k) := by
    rw [SimplicialObject.σ, Subsingleton.elim (SimplexCategory.σ 0)
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]
    rfl
  rw [← hΦ]
  refine isCoCartesianEdge_of_vertical_invertible hY ((Edge.mk' b).map Φ) (hb.map Φ)
    (s := X.hom.app _ k) ((congrArg (Y.hom.app _) hΦ).trans ?_)
  exact (ConcreteCategory.congr_hom (b.2 (op ⦋1⦌) (𝟙 _)) (X.left.σ 0 k)).trans
    (σ_naturality_apply X.hom 0 k)

/-- An invertible edge of maps over the base whose source carries an edge to a coCartesian edge
carries it to a coCartesian edge. -/
theorem isCoCartesianEdge_app_of_source (hY : IsCoCartesianFibration Y.hom)
    (b : (sHom X Y) _⦋1⦌) (hb : IsInvertibleEdge (Edge.mk' b)) (x : X.left _⦋1⦌)
    (hx : IsCoCartesianEdge Y.hom
      (b.1.app (op ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ 1).op x)) :
    IsCoCartesianEdge Y.hom (b.1.app (op ⦋1⦌) (𝟙 _) x) := by
  let t : Y.left _⦋2⦌ := b.1.app (op ⦋2⦌) (SimplexCategory.σ 0).op (X.left.σ 1 x)
  have hd : ∀ {i : Fin 3} {f : ⦋1⦌ ⟶ ⦋1⦌} {y : X.left _⦋1⦌},
      SimplexCategory.δ i ≫ SimplexCategory.σ 0 = f → X.left.δ i (X.left.σ 1 x) = y →
        Y.left.δ i t = b.1.app (op ⦋1⦌) f.op y := by
    rintro i _ _ rfl rfl
    exact (ConcreteCategory.congr_hom (b.1.naturality (SimplexCategory.δ i).op
      (SimplexCategory.σ 0).op) (X.left.σ 1 x)).symm
  have h := isCoCartesianEdge_long hY t
  rw [hd (i := 2) (f := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ 1)
      (by ext i; fin_cases i <;> rfl) (δ_comp_σ_succ_apply 1 x),
    hd (i := 0) (SimplexCategory.δ_comp_σ_self (i := 0))
      (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl x),
    hd (i := 1) (SimplexCategory.δ_comp_σ_succ (i := 0)) (δ_comp_σ_self_apply 1 x)] at h
  exact h hx (isCoCartesianEdge_component hY b hb _)

/-- A simplex of maps over the base whose edges are invertible and whose vertices carry coCartesian
edges to coCartesian edges carries the left part to the left part. -/
theorem app_mem_leftPart (hY : IsCoCartesianFibration Y.hom) {n m : SimplexCategoryᵒᵖ}
    {a : (sHom X Y).obj n} (ha : a ∈ (core (sHom X Y)).obj n)
    (hv : ∀ (v : ⦋0⦌ ⟶ n.unop) (e : X.left _⦋1⦌), IsCoCartesianEdge X.hom e →
      IsCoCartesianEdge Y.hom (((homEquiv' X Y).symm ((sHom X Y).map v.op a)).left.app _ e))
    (f : n ⟶ m) {x : X.left.obj m} (hx : x ∈ (leftPart X.hom).obj m) :
    a.1.app m f x ∈ (leftPart Y.hom).obj m := by
  intro e
  have h := isCoCartesianEdge_app_of_source hY ((sHom X Y).map (e ≫ f.unop).op a) (ha _)
    (X.left.map e.op x) (hv (SimplexCategory.δ 1 ≫ e ≫ f.unop) _ (hx e))
  exact (ConcreteCategory.congr_hom (a.1.naturality e.op f) x) ▸ h

/-- Maps over the base that respect the left parts, as maps between the left parts. -/
def leftPartSHom (M : (sHom X Y).Subcomplex)
    (hM : ∀ {n m : SimplexCategoryᵒᵖ} (a : (M : SSet.{u}).obj n) (f : n ⟶ m) {x : X.left.obj m},
      x ∈ (leftPart X.hom).obj m → a.1.1.app m f x ∈ (leftPart Y.hom).obj m) :
    (M : SSet.{u}) ⟶ sHom (overLeftPart X) (overLeftPart Y) where
  app n := ↾fun a => ⟨{
    app := fun m f => ↾fun x => ⟨a.1.1.app m f x.1, hM a f x.2⟩
    naturality := fun {c d} g f => by
      ext x
      have h := ConcreteCategory.congr_hom (a.1.1.naturality g f)
        (show (leftPart X.hom : SSet.{u}).obj c from x).1
      exact Subtype.ext h }, fun m f => by
    ext x
    exact ConcreteCategory.congr_hom (a.1.2 m f) (show (leftPart X.hom : SSet.{u}).obj m from x).1⟩
  naturality _ _ _ := rfl

end Maps

end InfinityCat.Straightening
