import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase

/-!
# Backward lifts of homotopies, fibre by fibre

Let `π : Z ⟶ B` be a coCartesian fibration and `H : Δ[1] ⊗ Z ⟶ A` a homotopy into the base of an
inner fibration `r : N ⟶ A`, with a lift `e : Z ⟶ N` of its end.  When homotopies with
coCartesian components that end at `e` can be extended from the boundary of a simplex in a fibre
of `π`, and coCartesian lifts can be moved along the `π`-coCartesian edges, they can be extended
from the boundary of every simplex: transport the simplex to the fibre over its last vertex,
extend there, and come back.

## Main results

* `InfinityCat.exists_backward_lift`: the resulting lift of `H` with end `e`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {Z B N A : SSet.{u}} {π : Z ⟶ B} {r : N ⟶ A}

/-- The target of the edge of a vertex of the internal hom from `Δ[1]` is the evaluation at the
vertex `1`. -/
theorem ihomEdge_δ_zero_eq (v : ((ihom (Δ[1] : SSet.{u})).obj N) _⦋0⦌) :
    N.δ 0 (ihomEdge v) =
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app N).app _ v := by
  rw [ihomEdge]
  change N.map (SimplexCategory.δ 0).op (SSet.yonedaEquiv _) = _
  rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp, yonedaEquiv_map]
  change ((ihom.ev Δ[1]).app N).app _ (_, _) = ((ihom.ev Δ[1]).app N).app _ (_, _)
  refine congrArg _ (Prod.ext ?_ ?_)
  · refine stdSimplex.ext _ _ fun i => ?_
    fin_cases i
    rfl
  · change ((ihom (Δ[1] : SSet.{u})).obj N).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]

/-- The vertex `i` of a standard simplex as a constant map. -/
theorem stdSimplex_map_const {a b : ℕ} (i : Fin (b + 1)) :
    (stdSimplex.map (SimplexCategory.const ⦋a⦌ ⦋b⦌ i) : (Δ[a] : SSet.{u}) ⟶ Δ[b]) =
      SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  refine SSet.yonedaEquiv.injective (stdSimplex.ext _ _ fun j => ?_)
  rfl

/-- The identity of a standard simplex. -/
theorem stdSimplex_map_id (a : ℕ) :
    (stdSimplex.map (𝟙 ⦋a⦌) : (Δ[a] : SSet.{u}) ⟶ Δ[a]) = 𝟙 _ :=
  stdSimplex.map_id _

/-- In a square, when the edges out of the first vertex and the edge into the last vertex along
one side are coCartesian, then so is the remaining edge. -/
theorem isCoCartesianEdge_of_square [Quasicategory A] (hr : InnerFibration r)
    (sq : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ N)
    (h₀ : IsCoCartesianEdge r (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ sq)))
    (h₁ : ∀ j : Fin 2, IsCoCartesianEdge r (SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ sq))) :
    IsCoCartesianEdge r (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ sq)) := by
  have hface : ∀ (a b : ⦋2⦌ ⟶ ⦋1⦌) (i : Fin 3),
      N.δ i (SSet.yonedaEquiv (lift (stdSimplex.map a) (stdSimplex.map b) ≫ sq)) =
        SSet.yonedaEquiv (lift (stdSimplex.map (SimplexCategory.δ i ≫ a))
          (stdSimplex.map (SimplexCategory.δ i ≫ b)) ≫ sq) := fun a b i => by
    change N.map (SimplexCategory.δ i).op _ = _
    rw [yonedaEquiv_naturality, ← Category.assoc, comp_lift]
    exact congrArg₂ (fun x y => SSet.yonedaEquiv (lift x y ≫ sq)) (stdSimplex.map_comp _ _).symm
      (stdSimplex.map_comp _ _).symm
  have hd : IsCoCartesianEdge r (SSet.yonedaEquiv
      (lift (stdSimplex.map (𝟙 ⦋1⦌)) (stdSimplex.map (𝟙 ⦋1⦌)) ≫ sq)) := by
    have h := IsCoCartesianEdge.long_of_triangle hr
      (SSet.yonedaEquiv (lift (stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))
        (stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) ≫ sq))
    rw [hface, hface, hface] at h
    rw [show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
          SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 by decide,
      show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by decide,
      show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by decide,
      show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
          SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 by decide,
      show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by decide,
      show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by decide,
      stdSimplex_map_const, stdSimplex_map_const, stdSimplex_map_id] at h
    rw [stdSimplex_map_id]
    exact h h₀ (h₁ 1)
  have h := IsCoCartesianEdge.second_of_triangle hr
    (SSet.yonedaEquiv (lift (stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
      (stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) ≫ sq))
  rw [hface, hface, hface] at h
  rw [show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 by decide,
    show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by decide,
    show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by decide,
    show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 by decide,
    show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by decide,
    show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by decide,
    stdSimplex_map_const, stdSimplex_map_const, stdSimplex_map_id] at h
  rw [stdSimplex_map_id] at hd
  exact h (h₁ 0) hd

/-- The homotopy that pushes a simplex to its last vertex. -/
def pushToLastVertex (n : ℕ) : (Δ[1] ⊗ Δ[n] : SSet.{u}) ⟶ Δ[n] :=
  mapOfPair ⟨fun x => if x.1 = 0 then x.2 else Fin.last n, fun x y h => by
    obtain ⟨h₁, h₂⟩ := h
    dsimp only
    split_ifs with hx hy hy
    · exact h₂
    · exact Fin.le_last _
    · exact absurd (le_antisymm (h₁.trans hy.le) (Fin.zero_le _)) hx
    · exact le_rfl⟩

/-- The homotopy to the last vertex starts at the identity. -/
theorem pushToLastVertex_zero (n : ℕ) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[n] : SSet.{u})) ≫ pushToLastVertex n =
      𝟙 _ :=
  SSet.yonedaEquiv.injective (stdSimplex.ext _ _ fun _ => rfl)

/-- The homotopy to the last vertex ends at the last vertex. -/
theorem pushToLastVertex_one (n : ℕ) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[n] : SSet.{u})) ≫ pushToLastVertex n =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) :=
  SSet.yonedaEquiv.injective (stdSimplex.ext _ _ fun _ => rfl)

/-- The homotopy to the last vertex is constant at the last vertex. -/
theorem pushToLastVertex_last (n : ℕ) :
    lift (fst (Δ[1] : SSet.{u}) Δ[0]) (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))) ≫
      pushToLastVertex n = SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
  ext d x
  refine stdSimplex.ext _ _ fun i => ?_
  exact ite_self _

section

variable [Quasicategory A] [InnerFibration r] [Quasicategory B]
  (hπ : IsCoCartesianFibration π) (H : Δ[1] ⊗ Z ⟶ A) (e : Z ⟶ N)
  (her : e ≫ r = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ H)
  (hstart : ∀ ε : Z _⦋1⦌, IsCoCartesianEdge π ε → ∀ y : N _⦋0⦌,
    r.app _ y = (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ H).app _ (Z.δ 1 ε) →
      ∃ f : N _⦋1⦌, N.δ 1 f = y ∧ IsCoCartesianEdge r f ∧
        r.app _ f = (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ H).app _ ε)
  (he : ∀ ε : Z _⦋1⦌, IsCoCartesianEdge π ε → N.IsInvertibleEdge (e.app _ ε))
  (hfib : ∀ (b : B _⦋0⦌) (n : ℕ) (z : Δ[n + 1] ⟶ Z), z ≫ π = SSet.const b →
    ∀ a : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ N,
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ a = ∂Δ[n + 1].ι ≫ z ≫ e →
      a ≫ r = Δ[1] ◁ (∂Δ[n + 1].ι ≫ z) ≫ H →
      (∀ i : Fin (n + 2), IsCoCartesianEdge r
        (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (boundaryVertex n i)) ≫ a))) →
      ∃ l : Δ[1] ⊗ Δ[n + 1] ⟶ N, Δ[1] ◁ ∂Δ[n + 1].ι ≫ l = a ∧
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l = z ≫ e ∧
          l ≫ r = Δ[1] ◁ z ≫ H)

include hπ her hstart he hfib

/-- A homotopy with coCartesian components given on the boundary of a simplex, with end `e`,
extends to the simplex when it does so for the simplices in the fibres. -/
theorem exists_backward_lift_simplex (n : ℕ) (z : Δ[n + 1] ⟶ Z)
    (a : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ N)
    (ha : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ a = ∂Δ[n + 1].ι ≫ z ≫ e)
    (har : a ≫ r = Δ[1] ◁ (∂Δ[n + 1].ι ≫ z) ≫ H)
    (hedge : ∀ i : Fin (n + 2), IsCoCartesianEdge r
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (boundaryVertex n i)) ≫ a))) :
    ∃ l : Δ[1] ⊗ Δ[n + 1] ⟶ N, Δ[1] ◁ ∂Δ[n + 1].ι ≫ l = a ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l = z ≫ e ∧
        l ≫ r = Δ[1] ◁ z ≫ H := by
  have := hπ.1
  -- the simplex moved to the fibre over its last vertex
  let last : (Δ[n + 1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))
  have : IsSplitMono (SSet.const last : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1]) :=
    ⟨⟨⟨SSet.const (stdSimplex.obj₀Equiv.symm 0),
      SSet.yonedaEquiv.injective (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))⟩⟩⟩
  obtain ⟨P, hPπ, hPlast, hP₀, hPedge⟩ := hπ.exists_transport_of_mono
    (SSet.const last : Δ[0] ⟶ Δ[n + 1]) z (pushToLastVertex (n + 1) ≫ z ≫ π)
    (SSet.const (z.app _ last))
    (by rw [← Category.assoc, pushToLastVertex_zero, Category.id_comp])
    (by
      rw [show (Δ[1] : SSet.{u}) ◁ SSet.const last = lift (fst _ Δ[0]) (SSet.const last) from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp),
        ← Category.assoc _ _ (z ≫ π), pushToLastVertex_last, const_comp, const_comp]
      rfl)
    (by rw [comp_const, const_comp])
    (fun k => by
      rw [comp_const]
      refine (congrArg (IsCoCartesianEdge π) ?_).mpr (isCoCartesianEdge_σ hπ.1 (z.app _ last))
      exact congrArg (fun f => Z.map (Quiver.Hom.op f) (z.app _ last)) (Subsingleton.elim _ _))
  let θ : (Δ[1] ⊗ (Δ[1] ⊗ Δ[n + 1]) : SSet.{u}) ⟶ Δ[1] ⊗ Z :=
    lift (snd _ _ ≫ fst _ _) (Δ[1] ◁ snd Δ[1] Δ[n + 1] ≫ P)
  let c₀ : ∀ Y : SSet.{u}, Y ⟶ Δ[1] ⊗ Y := fun Y =>
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Y)
  let c₁ : ∀ Y : SSet.{u}, Y ⟶ Δ[1] ⊗ Y := fun Y =>
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Y)
  have hc₁ : ∀ {Y Y' : SSet.{u}} (g : Y ⟶ Y'), c₁ Y ≫ Δ[1] ◁ g = g ≫ c₁ Y' := fun g => by
    simp [c₁, comp_lift]
  have hc₀ : ∀ {Y Y' : SSet.{u}} (g : Y ⟶ Y'), c₀ Y ≫ Δ[1] ◁ g = g ≫ c₀ Y' := fun g => by
    simp [c₀, comp_lift]
  have hθ₀ : c₀ _ ≫ θ = Δ[1] ◁ z := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [θ, c₀, comp_lift]) ?_
    simp only [θ, c₀, Category.assoc, lift_snd, lift_whiskerLeft_assoc, Category.id_comp,
      whiskerLeft_snd]
    rw [← hP₀, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
  have hθ₁ : c₁ _ ≫ θ = Δ[1] ◁ (c₁ _ ≫ P) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [θ, c₁, comp_lift]) ?_
    simp only [θ, c₁, Category.assoc, lift_snd, lift_whiskerLeft_assoc, Category.id_comp,
      whiskerLeft_snd]
    rw [← Category.assoc (snd _ _), comp_lift, comp_const, Category.comp_id]
  have hend : ∀ {Y : SSet.{u}} (j : Y ⟶ Δ[n + 1]),
      Δ[1] ◁ (c₁ Y ≫ Δ[1] ◁ j) ≫ θ = Δ[1] ◁ j ≫ P ≫ c₁ Z := fun {Y} j => by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [θ, c₁, comp_lift]) ?_
    simp only [θ, c₁, Category.assoc, lift_snd]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, whiskerLeft_snd,
      lift_snd_assoc, Category.id_comp, Category.comp_id]
  -- lift over the moved boundary
  let i₁ : (∂Δ[n + 1] : SSet.{u}) ⟶ Δ[1] ⊗ ∂Δ[n + 1] := c₁ _
  have : IsSplitMono i₁ := ⟨⟨⟨snd _ _, lift_snd _ _⟩⟩⟩
  let θ' : (Δ[1] ⊗ (Δ[1] ⊗ ∂Δ[n + 1]) : SSet.{u}) ⟶ Δ[1] ⊗ Z :=
    Δ[1] ◁ (Δ[1] ◁ ∂Δ[n + 1].ι) ≫ θ
  obtain ⟨g, hgr, hgi, hg₀, hgedge⟩ := exists_coCartesian_lift_homotopy_of_mono (p := r) i₁ a
    (θ' ≫ H) (Δ[1] ◁ ∂Δ[n + 1].ι ≫ P ≫ e)
    (by
      rw [har, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hθ₀]
      simp [c₀, comp_lift_assoc])
    (by
      simp only [θ', Category.assoc, her]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc _ θ H, hend]
      simp only [c₁, Category.assoc])
    (by
      rw [show i₁ ≫ a = ∂Δ[n + 1].ι ≫ z ≫ e from ha, ← hP₀]
      simp [comp_lift_assoc])
    (fun k => by
      have hk := he _ (hPedge (∂Δ[n + 1].ι.app _ k))
      refine (congrArg (IsCoCartesianEdge r) ?_).mpr
        (isCoCartesianEdge_of_isInvertibleEdge inferInstance
          (Edge.mk' (e.app _ (SSet.yonedaEquiv
            (lift (𝟙 Δ[1]) (SSet.const (∂Δ[n + 1].ι.app _ k)) ≫ P)))) hk)
      rw [lift_whiskerLeft_assoc, const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
      rfl)
    (fun k hk => by
      obtain ⟨s, i⟩ := k
      obtain ⟨s, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
      fin_cases s
      · let ε : Z _⦋1⦌ :=
          SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (∂Δ[n + 1].ι.app _ i)) ≫ P)
        have hε₀ : Z.δ 1 ε = z.app _ (∂Δ[n + 1].ι.app _ i) := by
          rw [← hP₀]
          change Z.map (SimplexCategory.δ 1).op _ = _
          rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp, yonedaEquiv_map]
          change P.app _ (_, _) = P.app _ (_, _)
          refine congrArg _ (Prod.ext (stdSimplex.ext _ _ fun j => ?_) ?_)
          · fin_cases j
            rfl
          · exact (const_app_zero (∂Δ[n + 1].ι.app _ i)
              (stdSimplex.objEquiv.symm (SimplexCategory.δ 1)) :)
        obtain ⟨f, hf₀, hf, hfr⟩ := hstart ε (hPedge _)
          (a.app _ (stdSimplex.obj₀Equiv.symm 0, i)) (by
            rw [hε₀]
            refine (ConcreteCategory.congr_hom (NatTrans.congr_app har _) _).trans ?_
            simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
            rfl)
        refine ⟨f, hf₀, hf, hfr.trans ?_⟩
        rw [← SSet.yonedaEquiv_comp]
        congr 1
      · refine absurd ⟨i, Prod.ext ?_ rfl⟩ hk
        exact const_app_zero (Y := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1) i)
  -- extend in the fibre over the last vertex
  obtain ⟨l₁, hl₁, hl₁e, hl₁r⟩ := hfib ((z ≫ π).app _ last) n (c₁ _ ≫ P)
    (by rw [Category.assoc, hPπ, ← Category.assoc, pushToLastVertex_one, const_comp]) (c₁ _ ≫ g)
    (by
      refine (Category.assoc _ _ _).symm.trans ?_
      have h : c₁ _ ≫ Δ[1] ◁ i₁ ≫ g = c₁ _ ≫ Δ[1] ◁ ∂Δ[n + 1].ι ≫ P ≫ e := by rw [hgi]
      rw [← Category.assoc, hc₁, ← Category.assoc (c₁ _) (Δ[1] ◁ ∂Δ[n + 1].ι), hc₁] at h
      simpa only [i₁, c₁, Category.assoc] using h)
    (by
      rw [Category.assoc, hgr]
      simp only [θ']
      rw [← Category.assoc, ← Category.assoc (c₁ _), hc₁, Category.assoc, Category.assoc,
        ← Category.assoc (c₁ _) θ H, hθ₁, ← MonoidalCategory.whiskerLeft_comp_assoc])
    (fun i => by
      have h := isCoCartesianEdge_of_square (r := r) inferInstance
        (Δ[1] ◁ lift (𝟙 Δ[1]) (SSet.const (boundaryVertex n i)) ≫ g)
        (by
          refine (congrArg (IsCoCartesianEdge r) ?_).mpr (hedge i)
          rw [← hg₀]
          simp [comp_lift_assoc, comp_lift])
        (fun j => by
          refine (congrArg (IsCoCartesianEdge r) ?_).mpr
            (hgedge (stdSimplex.obj₀Equiv.symm j, boundaryVertex n i))
          rw [lift_whiskerLeft_assoc, const_comp]
          refine congrArg (fun x => SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ g))
            (Prod.ext rfl ?_)
          exact (const_app_zero (boundaryVertex n i) (stdSimplex.obj₀Equiv.symm j) :))
      refine (congrArg (IsCoCartesianEdge r) ?_).mpr h
      simp [c₁, comp_lift_assoc, comp_lift])
  -- come back
  let A' : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).Subcomplex := Subcomplex.unionProd Λ[1, 1] ∂Δ[n + 1]
  have hA' : ∀ k, k ∈ A'.obj (op ⦋0⦌) := fun k =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  have hw : ∀ Y : SSet.{u}, (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ Y =
      snd _ _ ≫ c₁ Y := fun Y => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [whiskerRight_fst, horn_one_one_ι, comp_const, Category.assoc, lift_fst, comp_const]
    · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
  let g' : (A' : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj N :=
    (Subcomplex.unionProd.isPushout _ _).desc (curry g) (snd _ _ ≫ curry (P ≫ e)) (by
      rw [hw, Category.assoc, ← curry_natural_left, whiskerLeft_snd_assoc,
        ← curry_natural_left]
      exact congrArg (fun q => snd _ _ ≫ curry q) hgi)
  have hg'₁ : Δ[1] ◁ Subcomplex.unionProd.ι₁ Λ[1, 1] ∂Δ[n + 1] ≫ uncurry g' = g := by
    rw [← uncurry_natural_left, (Subcomplex.unionProd.isPushout _ _).inl_desc, uncurry_curry]
  have hg'₂ : Δ[1] ◁ Subcomplex.unionProd.ι₂ Λ[1, 1] ∂Δ[n + 1] ≫ uncurry g' =
      Δ[1] ◁ snd _ _ ≫ P ≫ e := by
    rw [← uncurry_natural_left, (Subcomplex.unionProd.isPushout _ _).inr_desc,
      uncurry_natural_left, uncurry_curry]
  obtain ⟨L, hLg, hL₁, hLr⟩ := exists_lift_homotopy_one (p := r) A' hA' (uncurry g') l₁ (θ ≫ H)
    (by
      change c₁ _ ≫ uncurry g' = _
      refine (Subcomplex.unionProd.isPushout _ _).hom_ext ?_ ?_
      · rw [← Category.assoc, ← hc₁, Category.assoc, hg'₁,
          Subcomplex.unionProd.ι₁_ι_assoc, hl₁]
      · rw [← Category.assoc, ← hc₁, Category.assoc, hg'₂,
          Subcomplex.unionProd.ι₂_ι_assoc, hw, Category.assoc, ← Category.assoc (c₁ _), hc₁,
          Category.assoc]
        exact congrArg (snd _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans hl₁e.symm))
    (by
      apply curry_injective
      rw [curry_natural_left, curry_natural_right, curry_uncurry]
      refine (Subcomplex.unionProd.isPushout _ _).hom_ext ?_ ?_
      · rw [(Subcomplex.unionProd.isPushout _ _).inl_desc_assoc, ← curry_natural_right, hgr,
          Subcomplex.unionProd.ι₁_ι_assoc, ← curry_natural_left]
        simp only [θ', Category.assoc]
      · rw [(Subcomplex.unionProd.isPushout _ _).inr_desc_assoc, Category.assoc,
          ← curry_natural_right, Subcomplex.unionProd.ι₂_ι_assoc, hw, Category.assoc,
          ← curry_natural_left]
        rw [Category.assoc, ← curry_natural_left, ← curry_natural_left]
        refine congrArg curry (congrArg (Δ[1] ◁ snd _ _ ≫ ·) ?_)
        rw [her, ← Category.assoc _ θ]
        have := hend (𝟙 (Δ[n + 1] : SSet.{u}))
        rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp] at this
        rw [this, Category.assoc])
    (by
      change l₁ ≫ r = c₁ _ ≫ θ ≫ H
      rw [hl₁r, ← Category.assoc, hθ₁])
    (fun m b _ hb => by
      -- the last vertex of a new simplex lies over the last vertex
      let k : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
        (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b
      have hk : k = (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv k.1), last) := by
        refine Prod.ext (Equiv.symm_apply_apply _ _).symm (stdSimplex.ext _ _ fun j => ?_)
        fin_cases j
        by_contra h
        refine hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_))
        rw [mem_boundary_iff_notMem_range]
        refine ⟨Fin.last (n + 1), fun ⟨x, hx⟩ => h (le_antisymm (Fin.le_last _) ?_)⟩
        exact hx.ge.trans (stdSimplex.monotone_apply b.2 (Fin.le_last x))
      let bv : (Δ[1] ⊗ ∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
        (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv k.1), boundaryVertex n (Fin.last _))
      let ε : N _⦋1⦌ := SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const bv) ≫ g)
      have hεr : r.app _ ε = A.σ 0 (H.app _
          (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv k.1), z.app _ last)) := by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, hgr]
        simp only [θ', θ, Category.assoc]
        rw [lift_whiskerLeft_assoc, const_comp, ← Category.assoc, comp_lift,
          lift_snd_assoc, lift_whiskerLeft_assoc, const_comp, const_comp]
        have hlast : lift (𝟙 Δ[1]) (SSet.const last) ≫ P = SSet.const (z.app _ last) := by
          have h := congrArg (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·) hPlast
          simpa [lift_whiskerLeft_assoc, const_app_zero] using h
        rw [show (snd Δ[1] Δ[n + 1]).app _ ((Δ[1] ◁ ∂Δ[n + 1].ι).app _ bv) = last from rfl,
          hlast, show ∀ (a : (Δ[1] : SSet.{u}) _⦋0⦌) (b : Z _⦋0⦌),
            lift (SSet.const a) (SSet.const b) = (SSet.const (a, b) : Δ[1] ⟶ Δ[1] ⊗ Z) from
            fun a b => rfl]
        refine (congrArg SSet.yonedaEquiv (const_comp _ _)).trans ?_
        exact congrArg (fun f => A.map (Quiver.Hom.op f) _) (Subsingleton.elim _ _)
      obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_of_degenerate (p := r) (e := ε)
        (hgedge bv) hεr
      refine ⟨I.ofEq ?_⟩
      change ε = _
      have hbv : (Subtype.mk k (hA' k) : A'.obj (op ⦋0⦌)) =
          (Subcomplex.unionProd.ι₁ Λ[1, 1] ∂Δ[n + 1]).app _ bv := Subtype.ext (hk.trans rfl)
      change _ = SSet.yonedaEquiv (lift (𝟙 Δ[1]) 
        (SSet.const (Y := (A' : SSet.{u})) ⟨k, hA' k⟩) ≫ uncurry g')
      simp only [ε, ← hg'₁, lift_whiskerLeft_assoc, const_comp]
      rw [← hbv])
  refine ⟨c₀ _ ≫ L, ?_, ?_, ?_⟩
  · rw [← hg₀, ← hg'₁, ← hLg]
    change _ = c₀ _ ≫ _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Subcomplex.unionProd.ι₁_ι,
      ← Category.assoc (c₀ _), hc₀, Category.assoc]
  · have h : c₀ _ ≫ Δ[1] ◁ (c₁ _ : (Δ[n + 1] : SSet.{u}) ⟶ _) ≫ L = z ≫ e := by
      have hc : (c₁ _ : (Δ[n + 1] : SSet.{u}) ⟶ _) = lift (SSet.const hornOneVertex) (𝟙 _) ≫
          Subcomplex.unionProd.ι₂ Λ[1, 1] ∂Δ[n + 1] ≫ A'.ι := by
        rw [Subcomplex.unionProd.ι₂_ι, lift_whiskerRight, const_comp]
        rfl
      rw [hc, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, Category.assoc, hLg, hg'₂, ← MonoidalCategory.whiskerLeft_comp_assoc,
        lift_snd, MonoidalCategory.whiskerLeft_id, Category.id_comp, ← Category.assoc, hP₀]
    rw [← h]
    simp [c₀, c₁, comp_lift_assoc, comp_lift]
  · rw [Category.assoc, hLr, ← Category.assoc, hθ₀]

/-- A homotopy with coCartesian components given on a simplicial subset, with end `e`, extends
when it does so at the vertices and for the simplices in the fibres. -/
theorem exists_backward_lift (C : Z.Subcomplex) (L₀ : Δ[1] ⊗ (C : SSet.{u}) ⟶ N)
    (hL₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ L₀ = C.ι ≫ e)
    (hL₀r : L₀ ≫ r = Δ[1] ◁ C.ι ≫ H)
    (hL₀edge : ∀ c : (C : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge r (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const c) ≫ L₀)))
    (hvert : ∀ z : Z _⦋0⦌, z ∉ C.obj (op ⦋0⦌) → ∃ f : N _⦋1⦌, N.δ 0 f = e.app _ z ∧
      IsCoCartesianEdge r f ∧ r.app _ f = SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const z) ≫ H)) :
    ∃ L : Δ[1] ⊗ Z ⟶ N, Δ[1] ◁ C.ι ≫ L = L₀ ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ L = e ∧ L ≫ r = H ∧
        ∀ z : Z _⦋0⦌,
          IsCoCartesianEdge r (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const z) ≫ L)) := by
  classical
  let ev : (ihom (Δ[1] : SSet.{u})).obj N ⟶ N :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app N
  let ρ : (ihom (Δ[1] : SSet.{u})).obj N ⟶ N ⊗ (ihom (Δ[1] : SSet.{u})).obj A :=
    lift ev ((ihom Δ[1]).map r)
  have hev : ∀ {Y : SSet.{u}} (b : Y ⟶ (ihom Δ[1]).obj N), b ≫ ev =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Y) ≫ uncurry b := fun {Y} b => by
    rw [uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc, comp_lift,
      comp_const, Category.comp_id]
  -- a map to the simplicial set of homotopies over a pair is a homotopy over it
  have hρ : ∀ {Y : SSet.{u}} (b : Y ⟶ (ihom Δ[1]).obj N) (w : Y ⟶ N) (v : Δ[1] ⊗ Y ⟶ A),
      b ≫ ρ = lift w (curry v) ↔
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Y) ≫ uncurry b = w ∧
          uncurry b ≫ r = v := fun {Y} b w v => by
    rw [comp_lift, hev]
    constructor
    · intro h
      have h₁ := h =≫ fst _ _
      have h₂ := h =≫ snd _ _
      rw [lift_fst, lift_fst] at h₁
      rw [lift_snd, lift_snd] at h₂
      exact ⟨h₁, by rw [← uncurry_natural_right, h₂, uncurry_curry]⟩
    · rintro ⟨h₁, h₂⟩
      rw [h₁, ← h₂, curry_natural_right, curry_uncurry]
  -- the lifts at the new vertices, as vertices of the internal hom
  have hvert' : ∀ z : Z _⦋0⦌, ∃ w : ((ihom (Δ[1] : SSet.{u})).obj N) _⦋0⦌,
      z ∉ C.obj (op ⦋0⦌) → N.δ 0 (ihomEdge w) = e.app _ z ∧ IsCoCartesianEdge r (ihomEdge w) ∧
        r.app _ (ihomEdge w) = SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const z) ≫ H) := fun z => by
    by_cases hz : z ∈ C.obj (op ⦋0⦌)
    · exact ⟨(exists_ihomEdge_eq (N.σ 0 (e.app _ z))).choose, fun h => absurd hz h⟩
    · obtain ⟨f, hf⟩ := hvert z hz
      obtain ⟨w, rfl⟩ := exists_ihomEdge_eq f
      exact ⟨w, fun _ => hf⟩
  choose g hg using hvert'
  have hgρ : ∀ z, z ∉ C.obj (op ⦋0⦌) → ρ.app _ (g z) = (lift e (curry H)).app _ z := fun z hz => by
    refine Prod.ext ?_ (ihomEdge_injective ?_)
    · change ev.app _ (g z) = e.app _ z
      exact (ihomEdge_δ_zero_eq _).symm.trans (hg z hz).1
    · change ihomEdge (((ihom (Δ[1] : SSet.{u})).map r).app _ (g z)) = ihomEdge ((curry H).app _ z)
      refine Eq.trans ?_ ((hg z hz).2.2.trans
        ((ihomEdge_app (curry H) z).trans (by rw [uncurry_curry])).symm)
      rw [ihomEdge, ihomEdge, ← SSet.yonedaEquiv_comp, Category.assoc, ← ihom.ev_naturality,
        lift_whiskerLeft_assoc, const_comp]
  obtain ⟨F, hFC, hFρ, hFg⟩ := exists_lift_of_vertices_and_boundaries ρ C (curry L₀)
    (lift e (curry H))
    (by rw [comp_lift C.ι e, ← curry_natural_left, hρ, uncurry_curry]; exact ⟨hL₀, hL₀r⟩)
    g hgρ fun n b _ a ha hvertices => by
      rw [← Category.assoc, comp_lift (∂Δ[n + 1].ι ≫ SSet.yonedaEquiv.symm b) e,
        ← curry_natural_left, hρ, Category.assoc] at ha
      obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_backward_lift_simplex hπ H e her hstart he hfib n
        (SSet.yonedaEquiv.symm b) (uncurry a) ha.1 ha.2 fun i => by
          rw [← ihomEdge_app]
          by_cases h : Z.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op b ∈ C.obj (op ⦋0⦌)
          · rw [(hvertices i).1 h]
            exact (congrArg (IsCoCartesianEdge r) ((ihomEdge_app (curry L₀) ⟨_, h⟩).trans
              (by rw [uncurry_curry]))).mpr (hL₀edge ⟨_, h⟩)
          · rw [(hvertices i).2 h]
            exact (hg _ h).2.1
      refine ⟨curry l, ?_, ?_⟩
      · rw [← curry_natural_left, hl₁, curry_uncurry]
      · rw [comp_lift (SSet.yonedaEquiv.symm b) e, ← curry_natural_left, hρ, uncurry_curry]
        exact ⟨hl₂, hl₃⟩
  obtain ⟨h₁, h₂⟩ := (hρ F e H).1 hFρ
  refine ⟨uncurry F, ?_, h₁, h₂, fun z => ?_⟩
  · rw [← uncurry_natural_left, hFC, uncurry_curry]
  · rw [← ihomEdge_app]
    by_cases hz : z ∈ C.obj (op ⦋0⦌)
    · rw [show F.app _ z = (curry L₀).app _ ⟨z, hz⟩ from
        (ConcreteCategory.congr_hom (NatTrans.congr_app hFC (op ⦋0⦌)) ⟨z, hz⟩)]
      exact (congrArg (IsCoCartesianEdge r) ((ihomEdge_app (curry L₀) ⟨z, hz⟩).trans
        (by rw [uncurry_curry]))).mpr (hL₀edge ⟨z, hz⟩)
    · rw [hFg z hz]
      exact (hg z hz).2.1

end

end InfinityCat
