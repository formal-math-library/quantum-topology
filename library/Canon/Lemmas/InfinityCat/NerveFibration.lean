/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/Quasicategory/StrictSegal.lean
  Copyright (c) 2024 Nick Ward. Authors: Johan Commelin, Emily Riehl, Nick Ward
Mathlib/AlgebraicTopology/SimplicialSet/Horn.lean
  Copyright (c) 2021 Kim Morrison. Authors: Johan Commelin, Kim Morrison, Adam Topaz, Joël Riou
-/
/-
Nerves of functors: lifting of horns against the map induced on nerves.
-/
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.Quasicategory.StrictSegal
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Path
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Horn lifting for the nerve of a functor

For a functor `P : E ⥤ B` the induced map `nerveMap P` of nerves is an inner fibration, and a
morphism of `E` that is coCartesian over `B` in the sense of ordinary category theory gives an
edge of the nerve of `E` against which all the outer horns `Λ[n + 2, 0]` starting with it can
be lifted.

## Main results

* `InfinityCat.innerFibration_nerveMap`: the map of nerves induced by a functor is an inner
  fibration.
* `InfinityCat.exists_lift_horn_zero_of_isCoCartesian`: horns `Λ[n + 2, 0]` whose first edge is
  a coCartesian morphism lift against the map of nerves.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite Finset SimplicialObject SimplexCategory

namespace InfinityCat

/-- The spine of the simplex `Δ[n + 3]` lies in the outer horn `Λ[n + 3, 0]`. -/
def hornZeroSpine (n : ℕ) : Path (Λ[n + 3, 0] : SSet.{u}) (n + 3) :=
  Λ[n + 3, 0].liftPath (stdSimplex.spineId (n + 3)) (by simp) (fun j => by
    convert! (horn.edge₃.{u} (n + 3) 0 j.castSucc j.succ
      (Fin.castSucc_lt_succ (i := j)).le (by omega)).2
    ext a
    fin_cases a <;> rfl)

/-- The spine of the outer horn is sent to the spine of the simplex by the inclusion. -/
theorem hornZeroSpine_map_ι (n : ℕ) :
    (hornZeroSpine.{u} n).map Λ[n + 3, 0].ι = stdSimplex.spineId (n + 3) :=
  rfl

/-- The image of the spine of a simplex under a map of simplicial sets is the spine of the
image of the simplex. -/
theorem spine_map_app {X Y : SSet.{u}} (σ : X ⟶ Y) {m : ℕ} (x : X _⦋m⦌) :
    (X.spine m x).map σ = Y.spine m (σ.app _ x) := by
  apply Path.ext
  · funext i
    exact NatTrans.naturality_apply σ _ x
  · funext i
    exact NatTrans.naturality_apply σ _ x

/-- The spine of the simplex given by a map from the standard simplex is the image of the spine
of the standard simplex. -/
theorem spine_yonedaEquiv {Y : SSet.{u}} {m : ℕ} (σ : Δ[m] ⟶ Y) :
    Y.spine m (yonedaEquiv σ) = (stdSimplex.spineId m).map σ :=
  (spine_map_app σ _).symm

/-- Two maps from a standard simplex to a strict Segal simplicial set are equal as soon as
they agree on the spine. -/
theorem hom_ext_of_spine {Y : SSet.{u}} [Y.IsStrictSegal] {m : ℕ} {σ τ : Δ[m] ⟶ Y}
    (h : (stdSimplex.spineId m).map σ = (stdSimplex.spineId m).map τ) : σ = τ := by
  apply yonedaEquiv.injective
  apply (StrictSegal.ofIsStrictSegal Y).spineInjective
  change Y.spine m _ = Y.spine m _
  rw [spine_yonedaEquiv, spine_yonedaEquiv, h]

/-- Two maps from a standard simplex to a strict Segal simplicial set are equal as soon as
they agree on a subcomplex that contains the spine. -/
theorem hom_ext_of_subcomplex {Y : SSet.{u}} [Y.IsStrictSegal] {m : ℕ}
    (A : (Δ[m] : SSet.{u}).Subcomplex) (p : Path (A : SSet.{u}) m)
    (hp : p.map A.ι = stdSimplex.spineId m) {σ τ : Δ[m] ⟶ Y} (h : A.ι ≫ σ = A.ι ≫ τ) :
    σ = τ := by
  apply hom_ext_of_spine
  rw [← hp]
  change p.map (A.ι ≫ σ) = p.map (A.ι ≫ τ)
  rw [h]

/-- The map of nerves induced by a functor is an inner fibration: an inner horn of the nerve
of the source has a filler, and its image is the given simplex of the nerve of the target
because the two agree on the spine. -/
theorem innerFibration_nerveMap {E B : Type u} [Category.{v} E] [Category.{v} B] (P : E ⥤ B) :
    InnerFibration (nerveMap P) := by
  rw [innerFibration_iff]
  intro A B' ι hι
  obtain ⟨i, h0, hn⟩ := hι
  constructor
  intro σ₀ τ sq
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' σ₀ h0 hn
  refine ⟨⟨⟨σ, hσ.symm, ?_⟩⟩⟩
  apply hom_ext_of_subcomplex _ (horn.spineId i h0 hn) rfl
  rw [← Category.assoc, ← hσ, sq.w]

/-- The triangle with vertices `k`, `k + 1`, `k + 2` lies in the outer horn `Λ[n + 3, 0]` as
soon as `k = 0` or the horn has dimension at least four. -/
def hornZeroTriangle (n k : ℕ) (h : k < n + 2) (hk : k = 0 ∨ 1 ≤ n) :
    (Λ[n + 3, 0] : SSet.{u}) _⦋2⦌ := by
  refine ⟨stdSimplex.triangle (n := n + 3) ⟨k, by omega⟩ ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩
    (by simp) (by simp), ?_⟩
  have hS : ¬ ({(0 : Fin (n + 4)), (⟨k, by omega⟩ : Fin (n + 4)),
      (⟨k + 1, by omega⟩ : Fin (n + 4)), (⟨k + 2, by omega⟩ : Fin (n + 4))} = Finset.univ) :=
      fun hS => by
    have hc := Finset.card_le_card hS.symm.le
    simp only [card_univ, Fintype.card_fin] at hc
    rcases hk with rfl | hn
    · have : #{(0 : Fin (n + 4)), (⟨0, by omega⟩ : Fin (n + 4)),
          (⟨0 + 1, by omega⟩ : Fin (n + 4)), (⟨0 + 2, by omega⟩ : Fin (n + 4))} ≤ 3 := by
        have h0 : (⟨0, by omega⟩ : Fin (n + 4)) = 0 := rfl
        rw [h0, Finset.insert_eq_of_mem (by simp)]
        exact Finset.card_le_three
      omega
    · have := Finset.card_le_four (a := (0 : Fin (n + 4)))
        (b := (⟨k, by omega⟩ : Fin (n + 4))) (c := (⟨k + 1, by omega⟩ : Fin (n + 4)))
        (d := (⟨k + 2, by omega⟩ : Fin (n + 4)))
      omega
  rw [Finset.eq_univ_iff_forall, not_forall] at hS
  obtain ⟨l, hl⟩ := hS
  simp only [mem_insert, mem_singleton, not_or] at hl
  simp only [horn_eq_iSup, Subfunctor.iSup_obj, Set.iUnion_coe_set,
    Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, stdSimplex.mem_face_iff,
    Nat.reduceAdd, mem_compl, mem_singleton, exists_prop]
  refine ⟨l, hl.1, fun a => ?_⟩
  fin_cases a
  · exact Ne.symm hl.2.1
  · exact Ne.symm hl.2.2.1
  · exact Ne.symm hl.2.2.2

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- For the simplex of a strict Segal simplicial set whose spine is the image of the spine of
an outer horn `Λ[n + 3, 0]`, the arrow `k` of the spine of its face `j ≠ 0` is the arrow `k`
of the spine of the face `j` of the horn, except possibly when `j = k + 1`, `k ≠ 0` and
`n = 0`: then the triangle with vertices `k`, `k + 1`, `k + 2` is not in the horn. -/
theorem spine_δ_arrow_hornZero {X : SSet.{u}} (sx : StrictSegal X) (n : ℕ)
    (σ₀ : (Λ[n + 3, 0] : SSet.{u}) ⟶ X) (j : Fin (n + 4)) (hj : j ≠ 0) (k : Fin (n + 2))
    (hk : j = k.succ.castSucc → ((k : ℕ) = 0 ∨ 1 ≤ n)) :
    (X.spine (n + 2) (X.δ j (sx.spineToSimplex ((hornZeroSpine n).map σ₀)))).arrow k =
      (X.spine (n + 2) (σ₀.app _ (horn.face 0 j hj))).arrow k := by
  conv_rhs => rw [spine_arrow]
  rw [← types_comp_apply (σ₀.app _) (X.map _), ← σ₀.naturality]
  obtain hlt | hgt | heq :
      k.succ.castSucc < j ∨ j < k.succ.castSucc ∨ j = k.succ.castSucc := by
    lia
  · rw [StrictSegal.spine_δ_arrow_lt sx _ hlt]
    dsimp only [Path.map_arrow, spine_arrow, Fin.coe_eq_castSucc]
    dsimp
    apply congr_arg
    apply Subtype.ext
    dsimp [horn.face, CosimplicialObject.δ]
    rw [dsimp% Subcomplex.yonedaEquiv_coe, Subfunctor.lift_ι, stdSimplex.map_apply,
      Quiver.Hom.unop_op, SSet.yonedaEquiv_map, Equiv.apply_symm_apply,
      mkOfSucc_δ_lt hlt]
    rfl
  · rw [StrictSegal.spine_δ_arrow_gt sx _ hgt]
    dsimp
    apply congr_arg
    apply Subtype.ext
    dsimp [horn.face, CosimplicialObject.δ]
    rw [dsimp% Subcomplex.yonedaEquiv_coe, Subfunctor.lift_ι, stdSimplex.map_apply,
      Quiver.Hom.unop_op, SSet.yonedaEquiv_map, Equiv.apply_symm_apply,
      mkOfSucc_δ_gt hgt]
    rfl
  · let triangle : (Λ[n + 3, 0] : SSet.{u}) _⦋2⦌ := hornZeroTriangle n k k.isLt (hk heq)
    have hi : ((hornZeroSpine n).map σ₀).interval k 2 (by have := k.isLt; omega) =
        X.spine 2 (σ₀.app _ triangle) := by
      ext m
      dsimp [spine_arrow, Path.map_interval, Path.map_arrow]
      rw [← dsimp% σ₀.naturality_apply]
      apply congr_arg
      apply Subtype.ext
      ext a : 1
      fin_cases a <;> fin_cases m <;> rfl
    rw [StrictSegal.spine_δ_arrow_eq sx _ heq, hi]
    simp only [StrictSegal.spineToDiagonal, diagonal, StrictSegal.spineToSimplex_spine_apply]
    rw [← types_comp_apply (σ₀.app _) (X.map _), ← σ₀.naturality, types_comp_apply]
    dsimp
    apply congr_arg
    apply Subtype.ext
    ext z : 1
    dsimp [horn.face]
    rw [dsimp% Subcomplex.yonedaEquiv_coe, Subfunctor.lift_ι, stdSimplex.map_apply,
      Quiver.Hom.unop_op, stdSimplex.map_apply, Quiver.Hom.unop_op]
    dsimp [CosimplicialObject.δ]
    rw [SSet.yonedaEquiv_map]
    simp only [Equiv.apply_symm_apply, triangle]
    rw [mkOfSucc_δ_eq heq]
    fin_cases z <;> rfl

variable {E B : Type u} [Category.{v} E] [Category.{v} B]

/-- Two one-step chains of morphisms are equal exactly when their morphisms are equal up to
the equalities of their sources and targets. -/
theorem mk₁_eq_mk₁_iff {a b c d : E} (f : a ⟶ b) (g : c ⟶ d) :
    ComposableArrows.mk₁ f = ComposableArrows.mk₁ g ↔
      ∃ (h₁ : a = c) (h₂ : b = d), f = eqToHom h₁ ≫ g ≫ eqToHom h₂.symm := by
  constructor
  · intro h
    have := (Arrow.mk_eq_mk_iff _ _).1 (DFunLike.congr_arg ComposableArrows.arrowEquiv h)
    obtain ⟨h₁, h₂, h₃⟩ := this
    exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨rfl, rfl, h⟩
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
    rw [h]

/-- A 2-simplex of the nerve whose first edge is a coCartesian morphism is determined by that
edge, its long edge and the image of its last edge. -/
theorem eq_of_δ_eq_of_isCoCartesian (P : E ⥤ B) {x y : E} (f : x ⟶ y)
    (hf : ∀ ⦃z : E⦄ (g : x ⟶ z) (w : P.obj y ⟶ P.obj z), P.map f ≫ w = P.map g →
      ∃! h : y ⟶ z, P.map h = w ∧ f ≫ h = g)
    (a b : (nerve E) _⦋2⦌) (ha : (nerve E).δ 2 a = ComposableArrows.mk₁ f)
    (hb : (nerve E).δ 2 b = ComposableArrows.mk₁ f) (h₁ : (nerve E).δ 1 a = (nerve E).δ 1 b)
    (h₀ : (nerveMap P).app _ ((nerve E).δ 0 a) = (nerveMap P).app _ ((nerve E).δ 0 b)) :
    a = b := by
  obtain ⟨a₀, a₁, a₂, u, u', rfl⟩ := ComposableArrows.mk₂_surjective a
  obtain ⟨b₀, b₁, b₂, v, v', rfl⟩ := ComposableArrows.mk₂_surjective b
  rw [nerve.δ₂_mk₂_eq] at ha hb
  rw [nerve.δ₁_mk₂_eq, nerve.δ₁_mk₂_eq] at h₁
  rw [nerve.δ₀_mk₂_eq, nerve.δ₀_mk₂_eq, nerveMap_app_mk₁, nerveMap_app_mk₁] at h₀
  obtain ⟨h1, h2, hu⟩ := (mk₁_eq_mk₁_iff _ _).1 ha.symm
  subst h1 h2
  obtain ⟨h1, h2, hv⟩ := (mk₁_eq_mk₁_iff _ _).1 hb.symm
  subst h1 h2
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hu hv
  subst hu hv
  obtain ⟨_, h2, h₁'⟩ := (mk₁_eq_mk₁_iff _ _).1 h₁
  subst h2
  obtain ⟨_, _, h₀'⟩ := (mk₁_eq_mk₁_iff _ _).1 h₀
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h₁' h₀'
  obtain ⟨h, -, huniq⟩ := hf (f ≫ v') (P.map v') (by rw [Functor.map_comp])
  rw [huniq u' ⟨h₀', h₁'⟩, huniq v' ⟨rfl, rfl⟩]


/-- The simplex with the spine of an outer horn is sent by a map to a strict Segal simplicial
set to the simplex that extends the image of the horn. -/
theorem app_spineToSimplex_hornZeroSpine {X Y : SSet.{u}} (sx : StrictSegal X)
    [Y.IsStrictSegal] (p : X ⟶ Y) (n : ℕ) (σ₀ : (Λ[n + 3, 0] : SSet.{u}) ⟶ X) (τ : Δ[n + 3] ⟶ Y)
    (hτ : σ₀ ≫ p = Λ[n + 3, 0].ι ≫ τ) :
    p.app _ (sx.spineToSimplex ((hornZeroSpine n).map σ₀)) = yonedaEquiv τ := by
  apply (StrictSegal.ofIsStrictSegal Y).spineInjective
  change Y.spine _ _ = Y.spine _ _
  rw [← spine_map_app, sx.spine_spineToSimplex_apply, spine_yonedaEquiv]
  change (hornZeroSpine n).map (σ₀ ≫ p) = ((hornZeroSpine n).map Λ[n + 3, 0].ι).map τ
  rw [hτ]
  rfl

/-- If the faces of the simplex with the spine of an outer horn are the faces of the horn, the
simplex is a lift of the horn. -/
theorem exists_lift_of_δ_spineToSimplex {X Y : SSet.{u}} (sx : StrictSegal X)
    [Y.IsStrictSegal] (p : X ⟶ Y) (n : ℕ) (σ₀ : (Λ[n + 3, 0] : SSet.{u}) ⟶ X) (τ : Δ[n + 3] ⟶ Y)
    (hτ : σ₀ ≫ p = Λ[n + 3, 0].ι ≫ τ)
    (h : ∀ (j : Fin (n + 4)) (hj : j ≠ 0),
      X.δ j (sx.spineToSimplex ((hornZeroSpine n).map σ₀)) = σ₀.app _ (horn.face 0 j hj)) :
    ∃ σ : Δ[n + 3] ⟶ X, Λ[n + 3, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = τ := by
  refine ⟨yonedaEquiv.symm (sx.spineToSimplex ((hornZeroSpine n).map σ₀)), ?_, ?_⟩
  · apply horn.hom_ext
    intro j hj
    rw [← h j hj, NatTrans.comp_app]
    rfl
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply,
      app_spineToSimplex_hornZeroSpine sx p n σ₀ τ hτ]

/-- Outer horns of dimension at least four in a strict Segal simplicial set lift against any
map to a strict Segal simplicial set. -/
theorem exists_lift_horn_zero_of_four_le {X Y : SSet.{u}} (sx : StrictSegal X)
    [Y.IsStrictSegal] (p : X ⟶ Y) (n : ℕ) (σ₀ : (Λ[n + 4, 0] : SSet.{u}) ⟶ X) (τ : Δ[n + 4] ⟶ Y)
    (hτ : σ₀ ≫ p = Λ[n + 4, 0].ι ≫ τ) :
    ∃ σ : Δ[n + 4] ⟶ X, Λ[n + 4, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = τ := by
  apply exists_lift_of_δ_spineToSimplex sx p (n + 1) σ₀ τ hτ
  intro j hj
  apply sx.spineInjective
  change X.spine _ _ = X.spine _ _
  apply Path.ext'
  intro k
  exact spine_δ_arrow_hornZero sx (n + 1) σ₀ j hj k (fun _ => Or.inr (by omega))


/-- The image of a face of a horn under the restriction of a simplex is the face of the
simplex. -/
theorem comp_app_horn_face {Y : SSet.{u}} {n : ℕ} (i j : Fin (n + 2)) (h : j ≠ i)
    (τ : Δ[n + 1] ⟶ Y) :
    (Λ[n + 1, i].ι ≫ τ).app _ (horn.face i j h) = Y.δ j (yonedaEquiv τ) := by
  obtain ⟨t, rfl⟩ := yonedaEquiv.symm.surjective τ
  rw [Equiv.apply_symm_apply]
  rfl

/-- The image of a face of a horn under the restriction of the map given by a simplex is the
face of the simplex. -/
theorem comp_app_horn_face_symm {Y : SSet.{u}} {n : ℕ} (i j : Fin (n + 2)) (h : j ≠ i)
    (t : Y _⦋n + 1⦌) :
    (Λ[n + 1, i].ι ≫ SSet.yonedaEquiv.symm t).app _ (horn.face i j h) = Y.δ j t :=
  rfl

/-- An outer horn of dimension three of the nerve whose first edge is a coCartesian morphism
lifts against the map of nerves. -/
theorem exists_lift_horn_three_of_isCoCartesian (P : E ⥤ B) {x y : E} (f : x ⟶ y)
    (hf : ∀ ⦃z : E⦄ (g : x ⟶ z) (w : P.obj y ⟶ P.obj z), P.map f ≫ w = P.map g →
      ∃! h : y ⟶ z, P.map h = w ∧ f ≫ h = g)
    (σ₀ : (Λ[3, 0] : SSet.{max u v}) ⟶ nerve E) (τ : Δ[3] ⟶ nerve B)
    (hτ : σ₀ ≫ nerveMap P = Λ[3, 0].ι ≫ τ)
    (hσ₀ : σ₀.app _ (horn.edge 3 0 0 1 (Fin.zero_le _) (by decide)) = ComposableArrows.mk₁ f) :
    ∃ σ : Δ[3] ⟶ nerve E, Λ[3, 0].ι ≫ σ = σ₀ ∧ σ ≫ nerveMap P = τ := by
  let sx := Nerve.strictSegal E
  have hface : ∀ (j : Fin 4) (hj : j ≠ 0), j ≠ 2 →
      (nerve E).δ j (sx.spineToSimplex ((hornZeroSpine 0).map σ₀)) =
        σ₀.app _ (horn.face 0 j hj) := by
    intro j hj hj2
    apply sx.spineInjective
    change (nerve E).spine _ _ = (nerve E).spine _ _
    apply Path.ext'
    intro k
    apply spine_δ_arrow_hornZero sx 0 σ₀ j hj k
    intro hjk
    left
    fin_cases k
    · rfl
    · exact absurd hjk hj2
  apply exists_lift_of_δ_spineToSimplex sx (nerveMap P) 0 σ₀ τ hτ
  intro j hj
  by_cases hj2 : j = 2
  · subst hj2
    have hps := app_spineToSimplex_hornZeroSpine sx (nerveMap P) 0 σ₀ τ hτ
    apply eq_of_δ_eq_of_isCoCartesian P f hf
    · have h3 := hface 3 (by decide) (by decide)
      have hd := SSet.δ_comp_δ_apply (S := nerve E) (i := (2 : Fin 3)) (j := (2 : Fin 3)) le_rfl
        (sx.spineToSimplex ((hornZeroSpine 0).map σ₀))
      change (nerve E).δ 2 ((nerve E).δ 3 _) = (nerve E).δ 2 ((nerve E).δ 2 _) at hd
      rw [← hd, h3, ← SSet.δ_naturality_apply, ← hσ₀]
      apply congrArg
      apply Subtype.ext
      ext i : 1
      fin_cases i <;> rfl
    · rw [← SSet.δ_naturality_apply, ← hσ₀]
      apply congrArg
      apply Subtype.ext
      ext i : 1
      fin_cases i <;> rfl
    · have h1 := hface 1 (by decide) (by decide)
      have hd := SSet.δ_comp_δ_apply (S := nerve E) (i := (1 : Fin 3)) (j := (1 : Fin 3)) le_rfl
        (sx.spineToSimplex ((hornZeroSpine 0).map σ₀))
      change (nerve E).δ 1 ((nerve E).δ 2 _) = (nerve E).δ 1 ((nerve E).δ 1 _) at hd
      rw [hd, h1, ← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply]
      apply congrArg
      apply Subtype.ext
      ext i : 1
      fin_cases i <;> rfl
    · rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply, hps, SSet.δ_naturality_apply]
      apply congrArg
      change _ = (σ₀ ≫ nerveMap P).app _ _
      rw [hτ, comp_app_horn_face]
  · exact hface j hj hj2


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The map of nerves induced by a functor sends a chain of two morphisms to the chain of
their images. -/
theorem nerveMap_app_mk₂ (P : E ⥤ B) {x₀ x₁ x₂ : E} (f : x₀ ⟶ x₁) (g : x₁ ⟶ x₂) :
    (nerveMap P).app (op ⦋2⦌) (ComposableArrows.mk₂ f g) =
      ComposableArrows.mk₂ (P.map f) (P.map g) :=
  ComposableArrows.ext₂ rfl rfl rfl (by simp [nerveMap_app]) (by simp [nerveMap_app]; rfl)

/-- An outer horn of dimension two of the nerve whose first edge is a coCartesian morphism
lifts against the map of nerves. -/
theorem exists_lift_horn_two_of_isCoCartesian (P : E ⥤ B) {x y : E} (f : x ⟶ y)
    (hf : ∀ ⦃z : E⦄ (g : x ⟶ z) (w : P.obj y ⟶ P.obj z), P.map f ≫ w = P.map g →
      ∃! h : y ⟶ z, P.map h = w ∧ f ≫ h = g)
    (σ₀ : (Λ[2, 0] : SSet.{max u v}) ⟶ nerve E) (τ : Δ[2] ⟶ nerve B)
    (hτ : σ₀ ≫ nerveMap P = Λ[2, 0].ι ≫ τ)
    (hσ₀ : σ₀.app _ (horn.edge 2 0 0 1 (Fin.zero_le _) (by decide)) = ComposableArrows.mk₁ f) :
    ∃ σ : Δ[2] ⟶ nerve E, Λ[2, 0].ι ≫ σ = σ₀ ∧ σ ≫ nerveMap P = τ := by
  have h2 : σ₀.app _ (horn.face 0 2 (by decide)) = ComposableArrows.mk₁ f := by
    rw [← hσ₀]
    apply congrArg
    apply Subtype.ext
    ext i : 1
    fin_cases i <;> rfl
  obtain ⟨x', z, g, h1⟩ :=
    ComposableArrows.mk₁_surjective (σ₀.app _ (horn.face 0 1 (by decide)))
  have hv : (nerve E).δ 1 (σ₀.app _ (horn.face 0 1 (by decide))) =
      (nerve E).δ 1 (σ₀.app _ (horn.face 0 2 (by decide))) := by
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply]
    apply congrArg
    apply Subtype.ext
    ext i : 1
    fin_cases i
    rfl
  rw [h1, h2] at hv
  have hx : x' = x := congrArg (fun a : ComposableArrows E 0 => a.obj 0) hv
  subst hx
  have ht2 : (nerve B).δ 2 (yonedaEquiv τ) = ComposableArrows.mk₁ (P.map f) := by
    rw [← comp_app_horn_face 0 2 (by decide), ← hτ, NatTrans.comp_app]
    change (nerveMap P).app _ (σ₀.app _ _) = _
    rw [h2, nerveMap_app_mk₁]
  have ht1 : (nerve B).δ 1 (yonedaEquiv τ) = ComposableArrows.mk₁ (P.map g) := by
    rw [← comp_app_horn_face 0 1 (by decide), ← hτ, NatTrans.comp_app]
    change (nerveMap P).app _ (σ₀.app _ _) = _
    rw [h1, nerveMap_app_mk₁]
  obtain ⟨b₀, b₁, b₂, w₁, w₂, ht⟩ := ComposableArrows.mk₂_surjective (yonedaEquiv τ)
  rw [ht, nerve.δ₂_mk₂_eq] at ht2
  rw [ht, nerve.δ₁_mk₂_eq] at ht1
  obtain ⟨e₀, e₁, hw₁⟩ := (mk₁_eq_mk₁_iff _ _).1 ht2.symm
  subst e₀ e₁
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hw₁
  subst hw₁
  obtain ⟨_, e₂, hw⟩ := (mk₁_eq_mk₁_iff _ _).1 ht1.symm
  subst e₂
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hw
  obtain ⟨h, ⟨hPh, hfh⟩, -⟩ := hf g w₂ hw.symm
  refine ⟨SSet.yonedaEquiv.symm (ComposableArrows.mk₂ f h), ?_, ?_⟩
  · apply horn.hom_ext
    intro j hj
    refine (comp_app_horn_face_symm (Y := nerve E) 0 j hj (ComposableArrows.mk₂ f h)).trans ?_
    fin_cases j
    · exact absurd rfl hj
    · exact (nerve.δ₁_mk₂_eq f h).trans ((congrArg ComposableArrows.mk₁ hfh).trans h1.symm)
    · exact (nerve.δ₂_mk₂_eq f h).trans h2.symm
  · have e1 : SSet.yonedaEquiv.symm (ComposableArrows.mk₂ f h) ≫ nerveMap P =
        SSet.yonedaEquiv.symm ((nerveMap P).app _ (ComposableArrows.mk₂ f h)) :=
      SSet.yonedaEquiv_symm_comp _ _
    have e2 : (nerveMap P).app (op ⦋2⦌) (ComposableArrows.mk₂ f h) = SSet.yonedaEquiv τ :=
      (nerveMap_app_mk₂ P f h).trans
        ((congrArg (ComposableArrows.mk₂ (P.map f)) hPh).trans ht.symm)
    exact e1.trans ((congrArg SSet.yonedaEquiv.symm e2).trans (Equiv.symm_apply_apply _ _))

/-- **Outer horns starting with a coCartesian morphism lift.**  Let `P : E ⥤ B` be a functor
and `f : x ⟶ y` a morphism of `E` that is coCartesian over `B` in the sense of ordinary
category theory: every `g : x ⟶ z` whose image factors as `P f ≫ w` factors uniquely as
`f ≫ h` with `P h = w`.  Then every horn `Λ[n + 2, 0] ⟶ nerve E` whose edge from the vertex
`0` to the vertex `1` is `f`, lying over a simplex `τ` of the nerve of `B`, extends to a
simplex of the nerve of `E` over `τ`. -/
theorem exists_lift_horn_zero_of_isCoCartesian (P : E ⥤ B) {x y : E} (f : x ⟶ y)
    (hf : ∀ ⦃z : E⦄ (g : x ⟶ z) (w : P.obj y ⟶ P.obj z), P.map f ≫ w = P.map g →
      ∃! h : y ⟶ z, P.map h = w ∧ f ≫ h = g)
    (n : ℕ) (σ₀ : (Λ[n + 2, 0] : SSet.{max u v}) ⟶ nerve E) (τ : Δ[n + 2] ⟶ nerve B)
    (hτ : σ₀ ≫ nerveMap P = Λ[n + 2, 0].ι ≫ τ) (H : #{(0 : Fin (n + 3)), 0, 1} ≤ n + 2)
    (hσ₀ : σ₀.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) H) = ComposableArrows.mk₁ f) :
    ∃ σ : Δ[n + 2] ⟶ nerve E, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ nerveMap P = τ := by
  match n with
  | 0 => exact exists_lift_horn_two_of_isCoCartesian P f hf σ₀ τ hτ hσ₀
  | 1 => exact exists_lift_horn_three_of_isCoCartesian P f hf σ₀ τ hτ hσ₀
  | n + 2 =>
    exact exists_lift_horn_zero_of_four_le (Nerve.strictSegal E) (nerveMap P) n σ₀ τ hτ

/-- Let `P : E ⥤ B` be a functor and `f : x ⟶ y` a morphism of `E`.  If every 2-simplex of the
nerve of `B` whose first edge is the image of `f` lifts to a 2-simplex of the nerve of `E` with
first edge `f` and any prescribed long edge over its long edge, then every morphism `g` out of
`x` whose image factors as `P f ≫ w` factors as `f ≫ h` with `P h = w`. -/
theorem exists_comp_eq_of_exists_two_simplex (P : E ⥤ B) {x y : E} (f : x ⟶ y)
    (H : ∀ h : (nerve E) _⦋1⦌, (nerve E).δ 1 h = (nerve E).δ 1 (ComposableArrows.mk₁ f) →
      ∀ τ : (nerve B) _⦋2⦌, (nerve B).δ 2 τ = (nerveMap P).app (op ⦋1⦌) (ComposableArrows.mk₁ f) →
        (nerve B).δ 1 τ = (nerveMap P).app (op ⦋1⦌) h →
          ∃ σ : (nerve E) _⦋2⦌, (nerve E).δ 2 σ = ComposableArrows.mk₁ f ∧
            (nerve E).δ 1 σ = h ∧ (nerveMap P).app (op ⦋2⦌) σ = τ)
    ⦃z : E⦄ (g : x ⟶ z) (w : P.obj y ⟶ P.obj z) (hw : P.map f ≫ w = P.map g) :
    ∃ h : y ⟶ z, P.map h = w ∧ f ≫ h = g := by
  obtain ⟨σ, h2, h1, hσ⟩ := H (ComposableArrows.mk₁ g) (ComposableArrows.ext₀ rfl)
    (ComposableArrows.mk₂ (P.map f) w)
    ((nerve.δ₂_mk₂_eq _ _).trans (nerveMap_app_mk₁ _ _).symm)
    ((nerve.δ₁_mk₂_eq _ _).trans
      ((congrArg ComposableArrows.mk₁ hw).trans (nerveMap_app_mk₁ _ _).symm))
  obtain ⟨a₀, a₁, a₂, u, v, rfl⟩ := ComposableArrows.mk₂_surjective σ
  rw [nerve.δ₂_mk₂_eq] at h2
  rw [nerve.δ₁_mk₂_eq] at h1
  obtain ⟨e0, e1, hu⟩ := (mk₁_eq_mk₁_iff _ _).1 h2
  subst e0 e1
  obtain ⟨_, e2, huv⟩ := (mk₁_eq_mk₁_iff _ _).1 h1
  subst e2
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hu huv
  subst hu
  have h0 := congrArg ((nerve B).δ 0) hσ
  rw [nerveMap_app_mk₂, nerve.δ₀_mk₂_eq, nerve.δ₀_mk₂_eq] at h0
  obtain ⟨_, _, hv⟩ := (mk₁_eq_mk₁_iff _ _).1 h0
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hv
  exact ⟨v, hv, huv⟩

set_option backward.isDefEq.respectTransparency false in
/-- The last face of a chain of three morphisms of the nerve forgets the last morphism. -/
theorem nerve_δ₃_mk₃ {x₀ x₁ x₂ x₃ : E} (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) (c : x₂ ⟶ x₃) :
    (nerve E).δ 3 (ComposableArrows.mk₃ a b c) = ComposableArrows.mk₂ a b :=
  ComposableArrows.ext₂ rfl rfl rfl (by simp; rfl) (by simp; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The face of index `2` of a chain of three morphisms of the nerve composes the last two
morphisms. -/
theorem nerve_δ₂_mk₃ {x₀ x₁ x₂ x₃ : E} (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) (c : x₂ ⟶ x₃) :
    (nerve E).δ 2 (ComposableArrows.mk₃ a b c) = ComposableArrows.mk₂ a (b ≫ c) :=
  ComposableArrows.ext₂ rfl rfl rfl (by simp; rfl) (by simp; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The face of index `1` of a chain of three morphisms of the nerve composes the first two
morphisms. -/
theorem nerve_δ₁_mk₃ {x₀ x₁ x₂ x₃ : E} (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) (c : x₂ ⟶ x₃) :
    (nerve E).δ 1 (ComposableArrows.mk₃ a b c) = ComposableArrows.mk₂ (a ≫ b) c :=
  ComposableArrows.ext₂ rfl rfl rfl (by simp; rfl) (by simp; rfl)

/-- Precomposing the map given by a simplex with a coface map gives the map of the face. -/
theorem stdSimplex_δ_comp_yonedaEquiv_symm {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (t : X _⦋n + 1⦌) :
    stdSimplex.δ i ≫ SSet.yonedaEquiv.symm t = SSet.yonedaEquiv.symm (X.δ i t) :=
  SSet.yonedaEquiv_symm_naturality_left _ _

end InfinityCat
