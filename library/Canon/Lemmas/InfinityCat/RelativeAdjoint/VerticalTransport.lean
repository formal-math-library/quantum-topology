import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalArrows
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.RelativeColimit
import Canon.Lemmas.InfinityCat.StronglyFinal

/-!
# Final and initial vertices over a map of coCartesian fibrations

Let `π : Z ⟶ Y` be an inner fibration over `S` and suppose that cylinders lift to `Z` and `Y`
from their starts, with components in classes of edges that `π` respects, as for two coCartesian
fibrations and a map that preserves coCartesian edges.  A boundary in `Z` over a simplex of `Y`
is then moved into the fibre over the last vertex of the simplex, filled there and moved back
(compare Lurie, *Higher topos theory*, Propositions 4.3.1.9 and 4.3.1.10).  So a vertex that is
final within its fibre is final over `π`, and a vertex is initial over `π` when all the targets
of the distinguished edges out of it are initial within their fibres.

The vertical arrows between values of maps of coCartesian fibrations are such a `Z`.

## Main definitions and results

* `InfinityCat.HasForwardTransport`: the lifting of cylinders from the end `0`.
* `InfinityCat.IsFibrewiseFinalOver`, `InfinityCat.IsFibrewiseInitialOver`.
* `InfinityCat.isFinalOver_of_isFibrewiseFinalOver`,
  `InfinityCat.isInitialOver_of_isFibrewiseInitialOver`: the two criteria.
* `InfinityCat.vertArrows.hasForwardTransport`: transport of vertical arrows.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {X X₀ X₁ N S T Y Z : SSet.{u}}

/-- Cylinders lift from their starts, relative to monomorphisms, with components in `𝒳`. -/
def HasForwardTransport (p : X ⟶ S) (𝒳 : X _⦋1⦌ → Prop) : Prop :=
  ∀ ⦃A K : SSet.{u}⦄ (i : A ⟶ K) [Mono i] (a : K ⟶ X) (H : Δ[1] ⊗ K ⟶ S) (g : Δ[1] ⊗ A ⟶ X),
    endIncl 0 K ≫ H = a ≫ p → g ≫ p = (Δ[1] : SSet.{u}) ◁ i ≫ H → endIncl 0 A ≫ g = i ≫ a →
      (∀ k, 𝒳 (cylinderEdge g k)) →
        ∃ l : Δ[1] ⊗ K ⟶ X, l ≫ p = H ∧ (Δ[1] : SSet.{u}) ◁ i ≫ l = g ∧
          endIncl 0 K ≫ l = a ∧ ∀ k, 𝒳 (cylinderEdge l k)

/-- A coCartesian fibration transports cylinders along coCartesian edges. -/
theorem IsCoCartesianFibration.hasForwardTransport {p : X ⟶ S} (hp : IsCoCartesianFibration p) :
    HasForwardTransport p (IsCoCartesianEdge p) :=
  fun _ _ i _ a H g hH hg hg₀ hk => hp.exists_transport_of_mono i a H g hH hg hg₀ hk

/-- The edge of a cylinder starts at the value of the start. -/
theorem δ_one_cylinderEdge {K : SSet.{u}} (g : Δ[1] ⊗ K ⟶ X) (k : K _⦋0⦌) :
    X.δ 1 (cylinderEdge g k) = (endIncl 0 K ≫ g).app _ k := by
  rw [cylinderEdge, SSet.yonedaEquiv_comp]
  refine (NatTrans.naturality_apply g _ _).symm.trans (congrArg (g.app _) (Prod.ext ?_ ?_))
  · exact asOrderHom_injective fun i => by fin_cases i; rfl
  · change K.map _ (K.map _ k) = k
    rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌)]
    simp

/-- The edge of a cylinder ends at the value of the end. -/
theorem δ_zero_cylinderEdge {K : SSet.{u}} (g : Δ[1] ⊗ K ⟶ X) (k : K _⦋0⦌) :
    X.δ 0 (cylinderEdge g k) = (endIncl 1 K ≫ g).app _ k := by
  rw [cylinderEdge, SSet.yonedaEquiv_comp]
  refine (NatTrans.naturality_apply g _ _).symm.trans (congrArg (g.app _) (Prod.ext ?_ ?_))
  · exact asOrderHom_injective fun i => by fin_cases i; rfl
  · change K.map _ (K.map _ k) = k
    rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌)]
    simp

/-- The exchange of the two interval factors of a square of cylinders. -/
abbrev squareSwap (T : SSet.{u}) : Δ[1] ⊗ Δ[1] ⊗ T ⟶ (Δ[1] ⊗ Δ[1] ⊗ T : SSet.{u}) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

/-- An end of the outer interval of an exchanged square is an end of the inner one. -/
theorem endIncl_squareSwap (ε : Fin 2) (T : SSet.{u}) :
    endIncl ε (Δ[1] ⊗ T) ≫ squareSwap T = (Δ[1] : SSet.{u}) ◁ endIncl ε T := by
  simp only [comp_lift, lift_snd_assoc, lift_fst, Category.id_comp]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · simp
  · simp

/-- An end of the inner interval of an exchanged square is an end of the outer one. -/
theorem whiskerLeft_endIncl_squareSwap (ε : Fin 2) (T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ◁ endIncl ε T ≫ squareSwap T = endIncl ε (Δ[1] ⊗ T) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · simp
  · simp

/-- The exchange is natural in the base. -/
theorem squareSwap_naturality {T' : SSet.{u}} (f : T' ⟶ T) :
    (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ f) ≫ squareSwap T =
      squareSwap T' ≫ (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ f) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · simp
  · simp

/-- The exchange is an involution. -/
theorem squareSwap_squareSwap (T : SSet.{u}) : squareSwap T ≫ squareSwap T = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · simp
  · simp

/-- The exchange keeps the base point. -/
theorem squareSwap_snd_snd (T : SSet.{u}) :
    squareSwap T ≫ snd _ _ ≫ snd _ _ = snd (Δ[1] : SSet.{u}) _ ≫ snd _ _ := by
  simp

/-- Every vertex of a cylinder lies on one of its ends. -/
theorem exists_endIncl_app_eq (z : (Δ[1] ⊗ T : SSet.{u}) _⦋0⦌) :
    ∃ ε k, (endIncl ε T).app _ k = z :=
  ⟨stdSimplex.obj₀Equiv z.1, z.2, Prod.ext (stdSimplex.obj₀Equiv.symm_apply_apply z.1) rfl⟩

namespace vertArrows

variable {q : N ⟶ S} {f₀ : X₀ ⟶ N} {f₁ : X₁ ⟶ N}

/-- The distinguished edges of vertical arrows: both objects move along distinguished edges. -/
def IsTransportEdge (𝒳₀ : X₀ _⦋1⦌ → Prop) (𝒳₁ : X₁ _⦋1⦌ → Prop)
    (e : (vertArrows q f₀ f₁) _⦋1⦌) : Prop :=
  𝒳₀ ((π₀ q f₀ f₁).app _ e) ∧ 𝒳₁ ((π₁ q f₀ f₁).app _ e)

/-- Vertical arrows are transported along given transports of their two objects, when the
arrows of `N` are. -/
theorem exists_transport_of_objects {𝒩 : N _⦋1⦌ → Prop} (hN : HasForwardTransport q 𝒩)
    {A K : SSet.{u}} (i : A ⟶ K) [Mono i] (a : K ⟶ vertArrows q f₀ f₁) {H : Δ[1] ⊗ K ⟶ S}
    {g : Δ[1] ⊗ A ⟶ vertArrows q f₀ f₁} (x₀ : Δ[1] ⊗ K ⟶ X₀) (x₁ : Δ[1] ⊗ K ⟶ X₁)
    (hx₀q : x₀ ≫ f₀ ≫ q = H) (hx₁q : x₁ ≫ f₁ ≫ q = H)
    (hg : g ≫ π₀ q f₀ f₁ ≫ f₀ ≫ q = (Δ[1] : SSet.{u}) ◁ i ≫ H)
    (hx₀i : (Δ[1] : SSet.{u}) ◁ i ≫ x₀ = g ≫ π₀ q f₀ f₁)
    (hx₁i : (Δ[1] : SSet.{u}) ◁ i ≫ x₁ = g ≫ π₁ q f₀ f₁)
    (hx₀a : endIncl 0 K ≫ x₀ = a ≫ π₀ q f₀ f₁) (hx₁a : endIncl 0 K ≫ x₁ = a ≫ π₁ q f₀ f₁)
    (hg₀ : endIncl 0 A ≫ g = i ≫ a) (hx₀k : ∀ k, 𝒩 (f₀.app _ (cylinderEdge x₀ k)))
    (hx₁k : ∀ k, 𝒩 (f₁.app _ (cylinderEdge x₁ k))) :
    ∃ m : Δ[1] ⊗ K ⟶ vertArrows q f₀ f₁, m ≫ π₀ q f₀ f₁ = x₀ ∧ m ≫ π₁ q f₀ f₁ = x₁ ∧
      (Δ[1] : SSet.{u}) ◁ i ≫ m = g ∧ endIncl 0 K ≫ m = a := by
  have hH : endIncl 0 K ≫ H = a ≫ π₀ q f₀ f₁ ≫ f₀ ≫ q := by rw [← hx₀q, reassoc_of% hx₀a]
  let B := endsUnion i
  let e : Fin 2 → (Δ[1] ⊗ K ⟶ N) := ![x₀ ≫ f₀, x₁ ≫ f₁]
  obtain ⟨w', hw', hw'c⟩ := endsUnion.exists_desc (Z := (ihom (Δ[1] : SSet.{u})).obj N) i
    (fun ε => curry (e ε)) (curry (squareSwap A ≫ arrow g)) (fun ε => by
      rw [← curry_natural_left, ← curry_natural_left]
      refine congrArg _ ?_
      rw [← Category.assoc, whiskerLeft_endIncl_squareSwap]
      match ε with
      | 0 =>
        change _ = _ ≫ x₀ ≫ f₀
        rw [endIncl_zero_arrow, reassoc_of% hx₀i]
      | 1 =>
        change _ = _ ≫ x₁ ≫ f₁
        rw [endIncl_one_arrow, reassoc_of% hx₁i])
  let w : Δ[1] ⊗ (B : SSet.{u}) ⟶ N := uncurry w'
  have hwe : ∀ ε, (Δ[1] : SSet.{u}) ◁ endsUnion.ofEnd i ε ≫ w = e ε := fun ε => by
    rw [← uncurry_natural_left, hw', uncurry_curry]
  have hwc : (Δ[1] : SSet.{u}) ◁ endsUnion.ofCylinder i ≫ w = squareSwap A ≫ arrow g := by
    rw [← uncurry_natural_left, hw'c, uncurry_curry]
  let v : Δ[1] ⊗ (Δ[1] ⊗ K) ⟶ S := (Δ[1] : SSet.{u}) ◁ snd _ _ ≫ H
  have hwv : w ≫ q = (Δ[1] : SSet.{u}) ◁ B.ι ≫ v := by
    refine curry_injective (endsUnion.hom_ext i (fun ε => ?_) ?_)
    · rw [← curry_natural_left, ← curry_natural_left, ← Category.assoc _ w q, hwe,
        ← whiskerLeft_comp_assoc, endsUnion.ofEnd_ι]
      refine congrArg _ ?_
      rw [← whiskerLeft_comp_assoc, lift_snd, whiskerLeft_id, Category.id_comp]
      match ε with
      | 0 =>
        change (x₀ ≫ f₀) ≫ q = H
        rw [Category.assoc, hx₀q]
      | 1 =>
        change (x₁ ≫ f₁) ≫ q = H
        rw [Category.assoc, hx₁q]
    · rw [← curry_natural_left, ← curry_natural_left, ← Category.assoc _ w q, hwc,
        ← whiskerLeft_comp_assoc, endsUnion.ofCylinder_ι]
      refine congrArg _ ?_
      rw [← whiskerLeft_comp_assoc, whiskerLeft_snd, whiskerLeft_comp_assoc, Category.assoc,
        arrow_comp_proj, hg, ← Category.assoc, ← Category.assoc]
      simp only [← Category.assoc]
      refine congrArg (· ≫ H) ?_
      refine congrArg (· ≫ (Δ[1] : SSet.{u}) ◁ i) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  obtain ⟨L, hLq, hLB, hLa, -⟩ := hN B.ι (arrow a) v w
    (by
      rw [← endIncl_naturality_assoc, hH, arrow_comp_proj])
    hwv
    (endsUnion.hom_ext i (fun ε => by
      rw [endIncl_naturality_assoc, hwe, ← Category.assoc _ B.ι, endsUnion.ofEnd_ι]
      match ε with
      | 0 =>
        change endIncl 0 _ ≫ x₀ ≫ f₀ = _
        rw [endIncl_zero_arrow, reassoc_of% hx₀a]
      | 1 =>
        change endIncl 0 _ ≫ x₁ ≫ f₁ = _
        rw [endIncl_one_arrow, reassoc_of% hx₁a]) (by
      rw [endIncl_naturality_assoc, hwc, ← Category.assoc _ B.ι, endsUnion.ofCylinder_ι,
        ← Category.assoc, endIncl_squareSwap, ← arrow_comp, ← arrow_comp, hg₀]))
    (fun k => by
      obtain ⟨ε, x, hx⟩ := exists_endIncl_app_eq k.1
      obtain rfl : k = (endsUnion.ofEnd i ε).app _ x := Subtype.ext hx.symm
      rw [← cylinderEdge_whiskerLeft, hwe]
      match ε with
      | 0 =>
        change 𝒩 (cylinderEdge (x₀ ≫ f₀) x)
        rw [cylinderEdge_comp]
        exact hx₀k x
      | 1 =>
        change 𝒩 (cylinderEdge (x₁ ≫ f₁) x)
        rw [cylinderEdge_comp]
        exact hx₁k x)
  have hLe : ∀ ε, (Δ[1] : SSet.{u}) ◁ endIncl ε K ≫ L = e ε := fun ε => by
    rw [← endsUnion.ofEnd_ι i ε, whiskerLeft_comp_assoc, hLB, hwe]
  have hLc : (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ i) ≫ L = squareSwap A ≫ arrow g := by
    rw [← endsUnion.ofCylinder_ι i, whiskerLeft_comp_assoc, hLB, hwc]
  obtain ⟨m, hm₀, hm₁, hma⟩ := exists_lift (q := q) (f₀ := f₀) (f₁ := f₁) x₀ x₁
    (squareSwap K ≫ L) (by rw [← Category.assoc, endIncl_squareSwap, hLe 0]; rfl)
    (by rw [← Category.assoc, endIncl_squareSwap, hLe 1]; rfl)
    (by
      rw [hx₀q, Category.assoc, hLq]
      simp only [v, ← Category.assoc]
      refine congrArg (· ≫ H) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp)
  refine ⟨m, hm₀, hm₁, hom_ext ?_ ?_ ?_, hom_ext ?_ ?_ ?_⟩
  · rw [Category.assoc, hm₀, hx₀i]
  · rw [Category.assoc, hm₁, hx₁i]
  · rw [arrow_comp, hma, ← Category.assoc, squareSwap_naturality, Category.assoc, hLc,
      ← Category.assoc, squareSwap_squareSwap, Category.id_comp]
  · rw [Category.assoc, hm₀, hx₀a]
  · rw [Category.assoc, hm₁, hx₁a]
  · rw [arrow_comp, hma, ← Category.assoc, whiskerLeft_endIncl_squareSwap, hLa]

/-- Vertical arrows are transported when their two objects and the arrows of `N` are. -/
theorem hasForwardTransport {𝒳₀ : X₀ _⦋1⦌ → Prop} {𝒳₁ : X₁ _⦋1⦌ → Prop}
    {𝒩 : N _⦋1⦌ → Prop} (h₀ : HasForwardTransport (f₀ ≫ q) 𝒳₀)
    (h₁ : HasForwardTransport (f₁ ≫ q) 𝒳₁) (hN : HasForwardTransport q 𝒩)
    (hf₀ : ∀ e, 𝒳₀ e → 𝒩 (f₀.app _ e)) (hf₁ : ∀ e, 𝒳₁ e → 𝒩 (f₁.app _ e)) :
    HasForwardTransport (π₀ q f₀ f₁ ≫ f₀ ≫ q) (IsTransportEdge 𝒳₀ 𝒳₁) := by
  intro A K i _ a H g hH hg hg₀ hk
  obtain ⟨x₀, hx₀q, hx₀i, hx₀a, hx₀k⟩ := h₀ i (a ≫ π₀ q f₀ f₁) H (g ≫ π₀ q f₀ f₁)
    (by rw [hH, Category.assoc]) (by rw [← hg, Category.assoc])
    (by rw [← Category.assoc, hg₀, Category.assoc])
    (fun k => by rw [cylinderEdge_comp]; exact (hk k).1)
  obtain ⟨x₁, hx₁q, hx₁i, hx₁a, hx₁k⟩ := h₁ i (a ≫ π₁ q f₀ f₁) H (g ≫ π₁ q f₀ f₁)
    (by rw [hH, Category.assoc, π₁_comp_proj])
    (by rw [← hg, Category.assoc, π₁_comp_proj])
    (by rw [← Category.assoc, hg₀, Category.assoc])
    (fun k => by rw [cylinderEdge_comp]; exact (hk k).2)
  obtain ⟨m, hm₀, hm₁, hmi, hma⟩ := exists_transport_of_objects hN i a x₀ x₁ hx₀q hx₁q hg hx₀i
    hx₁i hx₀a hx₁a hg₀ (fun k => hf₀ _ (hx₀k k)) (fun k => hf₁ _ (hx₁k k))
  refine ⟨m, by rw [← Category.assoc, hm₀, hx₀q], hmi, hma, fun k => ⟨?_, ?_⟩⟩
  · rw [← cylinderEdge_comp, hm₀]
    exact hx₀k k
  · rw [← cylinderEdge_comp, hm₁]
    exact hx₁k k

end vertArrows

/-- A boundary over a simplex of the base that lies in one fibre fills when it ends at `z`. -/
def IsFibrewiseFinalOver (π : Z ⟶ Y) (qY : Y ⟶ S) (z : Z _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ Z) (τ : Δ[n + 1] ⟶ Y),
    σ ≫ π = ∂Δ[n + 1].ι ≫ τ → σ.app _ (boundaryVertex n (Fin.last (n + 1))) = z →
      τ ≫ qY = SSet.const (qY.app _ (π.app _ z)) →
        ∃ l : Δ[n + 1] ⟶ Z, ∂Δ[n + 1].ι ≫ l = σ ∧ l ≫ π = τ

/-- A boundary over a simplex of the base that lies in one fibre fills when it starts at `z`. -/
def IsFibrewiseInitialOver (π : Z ⟶ Y) (qY : Y ⟶ S) (z : Z _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ Z) (τ : Δ[n + 1] ⟶ Y),
    σ ≫ π = ∂Δ[n + 1].ι ≫ τ → σ.app _ (boundaryVertex n 0) = z →
      τ ≫ qY = SSet.const (qY.app _ (π.app _ z)) →
        ∃ l : Δ[n + 1] ⟶ Z, ∂Δ[n + 1].ι ≫ l = σ ∧ l ≫ π = τ

section

variable {π : Z ⟶ Y} {qY : Y ⟶ S} {𝒵 : Z _⦋1⦌ → Prop} {𝒴 : Y _⦋1⦌ → Prop}

/-- A boundary fills as soon as its transport into the fibre over the last vertex of the simplex
of the base does. -/
theorem exists_filler_of_fibre [InnerFibration π] [Quasicategory Y]
    (hZ : HasForwardTransport (π ≫ qY) 𝒵) (hY : HasForwardTransport qY 𝒴)
    (hdeg : ∀ z, 𝒵 (Z.σ 0 z)) (hπ : ∀ e, 𝒵 e → 𝒴 (π.app _ e))
    {n : ℕ} (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ Z) (τ : Δ[n + 1] ⟶ Y)
    (hστ : σ ≫ π = ∂Δ[n + 1].ι ≫ τ)
    (hfib : ∀ (σ' : (∂Δ[n + 1] : SSet.{u}) ⟶ Z) (τ' : Δ[n + 1] ⟶ Y),
      σ' ≫ π = ∂Δ[n + 1].ι ≫ τ' →
      τ' ≫ qY = SSet.const
        (qY.app _ (π.app _ (σ.app _ (boundaryVertex n (Fin.last (n + 1)))))) →
      σ'.app _ (boundaryVertex n (Fin.last (n + 1))) =
        σ.app _ (boundaryVertex n (Fin.last (n + 1))) →
      (∃ e : Edge (σ.app _ (boundaryVertex n 0)) (σ'.app _ (boundaryVertex n 0)), 𝒵 e.edge) →
        ∃ l : Δ[n + 1] ⟶ Z, ∂Δ[n + 1].ι ≫ l = σ' ∧ l ≫ π = τ') :
    ∃ l : Δ[n + 1] ⟶ Z, ∂Δ[n + 1].ι ≫ l = σ ∧ l ≫ π = τ := by
  let pL : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  let jL : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) := SSet.const pL
  let L : (Δ[n + 1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))
  let v : Δ[1] ⊗ Δ[n + 1] ⟶ S := contractToLast (n + 1) ≫ τ ≫ qY
  have hv₀ : endIncl 0 Δ[n + 1] ≫ v = τ ≫ qY := by
    refine Eq.trans ?_ (Category.id_comp _)
    rw [← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext d y
    exact contractToLast_app_zero (n + 1) d y
  have hv₁ : endIncl 1 Δ[n + 1] ≫ v = SSet.const (qY.app _ (τ.app _ L)) := by
    rw [← Category.assoc,
      show endIncl 1 Δ[n + 1] ≫ contractToLast (n + 1) = SSet.const L from by
        ext d y
        exact contractToLast_app_one (n + 1) d y, const_comp]
    rfl
  have hL : τ.app _ L = π.app _ (σ.app _ pL) :=
    (congrArg (fun f : (∂Δ[n + 1] : SSet.{u}) ⟶ Y => f.app _ pL) hστ).symm
  have hconst : (Δ[1] : SSet.{u}) ◁ (SSet.const L : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1]) ≫ v =
      SSet.const (qY.app _ (τ.app _ L)) := by
    rw [← Category.assoc,
      show (Δ[1] : SSet.{u}) ◁ (SSet.const L : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1]) ≫
          contractToLast (n + 1) = SSet.const L from by
        ext d ⟨s, y⟩
        exact contractToLast_app_last (n + 1) d _ (fun l => rfl) s, const_comp]
    rfl
  have hjι : jL ≫ ∂Δ[n + 1].ι = SSet.const L := const_comp _ _
  have hjσ : jL ≫ σ = SSet.const (σ.app _ pL) := const_comp _ _
  -- the boundary moved into the fibre
  obtain ⟨cZ, hcZq, hcZi, hcZ₀, hcZk⟩ := hZ jL σ ((Δ[1] : SSet.{u}) ◁ ∂Δ[n + 1].ι ≫ v)
    (snd _ _ ≫ jL ≫ σ)
    (by rw [← endIncl_naturality_assoc, hv₀, ← Category.assoc σ, hστ, Category.assoc])
    (by
      rw [Category.assoc, hjσ, const_comp, comp_const, ← whiskerLeft_comp_assoc, hjι, hconst, hL]
      rfl)
    (by rw [lift_snd_assoc, Category.id_comp])
    (fun k => by rw [cylinderEdge_snd]; exact hdeg _)
  -- the simplex of the base moved into the fibre
  obtain ⟨cY, hcYq, hcYi, hcY₀, -⟩ := hY ∂Δ[n + 1].ι τ v (cZ ≫ π) hv₀
    (by rw [Category.assoc, hcZq]) (by rw [← Category.assoc, hcZ₀, hστ])
    (fun k => by rw [cylinderEdge_comp]; exact hπ _ (hcZk k))
  have hlast : (endIncl 1 _ ≫ cZ).app _ pL = σ.app _ pL := by
    have h : jL ≫ endIncl 1 _ ≫ cZ = jL ≫ σ := by
      rw [endIncl_naturality_assoc, hcZi, lift_snd_assoc, Category.id_comp]
    rw [const_comp, hjσ] at h
    have := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Z => f.app _ (stdSimplex.obj₀Equiv.symm 0)) h
    simpa using this
  obtain ⟨l', hl'σ, hl'τ⟩ := hfib (endIncl 1 _ ≫ cZ) (endIncl 1 _ ≫ cY)
    (by rw [Category.assoc, endIncl_naturality_assoc, hcYi])
    (by rw [Category.assoc, hcYq, hv₁, hL])
    hlast
    ⟨Edge.mk (cylinderEdge cZ (boundaryVertex n 0))
      ((δ_one_cylinderEdge _ _).trans (by rw [hcZ₀])) (δ_zero_cylinderEdge _ _), hcZk _⟩
  -- the filler moved back
  have hvert : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨l, hl₁, -, hl₃⟩ := exists_lift_homotopy_one (p := π) ∂Δ[n + 1] hvert cZ l' cY hl'σ.symm
    hcYi.symm hl'τ
    (fun m b _ hb => by
      have e : (⟨(Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b, hvert _⟩ :
            (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = pL := by
        have hs : Function.Surjective (stdSimplex.asOrderHom b) := by
          by_contra h
          exact hb h
        obtain ⟨l, hl⟩ := hs (Fin.last (n + 1))
        refine Subtype.ext (asOrderHom_injective fun i => le_antisymm (Fin.le_last _) ?_)
        exact hl.ge.trans ((stdSimplex.asOrderHom b).monotone (Fin.le_last l))
      refine (congrArg (fun z => Nonempty (Edge.mk' (cylinderEdge cZ z)).InvStruct) e).mpr ?_
      have h : cylinderEdge cZ pL = Z.σ 0 (σ.app _ pL) := by
        have h' := congrArg (fun f => cylinderEdge f (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) hcZi
        simp only [cylinderEdge_whiskerLeft, cylinderEdge_snd] at h'
        exact h'
      exact ⟨(Edge.InvStruct.invStructId (σ.app _ pL)).ofEq h.symm⟩)
  refine ⟨endIncl 0 _ ≫ l, ?_, ?_⟩
  · rw [endIncl_naturality_assoc, hl₁, hcZ₀]
  · rw [Category.assoc, hl₃, hcY₀]

/-- A vertex that is final within its fibre is final over the map. -/
theorem isFinalOver_of_isFibrewiseFinalOver [InnerFibration π] [Quasicategory Y]
    (hZ : HasForwardTransport (π ≫ qY) 𝒵) (hY : HasForwardTransport qY 𝒴)
    (hdeg : ∀ z, 𝒵 (Z.σ 0 z)) (hπ : ∀ e, 𝒵 e → 𝒴 (π.app _ e)) {z : Z _⦋0⦌}
    (hz : IsFibrewiseFinalOver π qY z) : IsFinalOver π z := fun n σ τ hστ hσz =>
  exists_filler_of_fibre hZ hY hdeg hπ σ τ hστ fun σ' τ' h hq hl _ =>
    hz n σ' τ' h (hl.trans hσz) (by rw [hq, hσz])

/-- A vertex is initial over the map when the targets of the distinguished edges out of it are
initial within their fibres. -/
theorem isInitialOver_of_isFibrewiseInitialOver [InnerFibration π] [Quasicategory Y]
    (hZ : HasForwardTransport (π ≫ qY) 𝒵) (hY : HasForwardTransport qY 𝒴)
    (hdeg : ∀ z, 𝒵 (Z.σ 0 z)) (hπ : ∀ e, 𝒵 e → 𝒴 (π.app _ e)) {z : Z _⦋0⦌}
    (hz : ∀ (z' : Z _⦋0⦌) (e : Edge z z'), 𝒵 e.edge → IsFibrewiseInitialOver π qY z') :
    IsInitialOver π z := fun n σ τ hστ hσz => by
  refine exists_filler_of_fibre hZ hY hdeg hπ σ τ hστ fun σ' τ' h hq _ he => ?_
  obtain ⟨e, he⟩ := he
  refine hz _ (e.ofEq hσz rfl) he n σ' τ' h rfl ?_
  rw [hq]
  refine congrArg _ ?_
  -- every vertex of a simplex in one fibre has the same image
  have h₀ := congrArg (fun f : (∂Δ[n + 1] : SSet.{u}) ⟶ Y =>
    qY.app _ (f.app _ (boundaryVertex n 0))) h
  have h₁ := congrArg (fun f : (Δ[n + 1] : SSet.{u}) ⟶ S =>
    f.app _ (boundaryVertex.{u} n 0).1) hq
  simpa using (h₀.trans h₁).symm

end

end InfinityCat
