import Canon.Lemmas.InfinityCat.LocalObjects.Invertible

/-!
# Calculus of orthogonal maps

Lifts along an orthogonal map exist and are unique up to homotopy.  For a map that lifts
homotopies from the end `1` and a homotopy with orthogonal components, the end `0` is orthogonal
relative to every simplicial subset; so a vertex onto which a simplicial set deforms from the
end `0` along orthogonal edges is orthogonal, and orthogonal edges move across squares with
orthogonal sides.

## Main results

* `InfinityCat.IsOrth.exists_lift`, `InfinityCat.IsOrth.exists_homotopy`.
* `InfinityCat.LiftsHomotopiesFromOne.isOrth_unionProd_zero`: relative cylinders from the end `0`.
* `InfinityCat.LiftsHomotopiesFromOne.isOrth_const_of_contraction`: contractions from a vertex.
* `InfinityCat.LiftsHomotopiesFromOne.isOrth_of_square`: squares.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {R C A B K W : SSet.{u}} {π : R ⟶ C}

/-- A lift on the source of an orthogonal map extends. -/
theorem IsOrth.exists_lift {p : W ⟶ C} {i : A ⟶ W} (hi : IsOrth π p i) (a : A ⟶ R)
    (ha : a ≫ π = i ≫ p) : ∃ l : W ⟶ R, i ≫ l = a ∧ l ≫ π = p := by
  obtain ⟨e⟩ := exists_hom_bot_tensor (Δ[0] : SSet.{u}) W R
  obtain ⟨g, hg₁, -, hg⟩ := hi (⊥ : (Δ[0] : SSet.{u}).Subcomplex) (snd _ _ ≫ a) e
    (by rw [Category.assoc, ha]) (bot_tensor_hom_ext _ _) (bot_tensor_hom_ext _ _)
  let s : ∀ Y : SSet.{u}, Y ⟶ Δ[0] ⊗ Y := fun Y =>
    lift (stdSimplex.isTerminalObj₀.from Y) (𝟙 Y)
  refine ⟨s W ≫ g, ?_, ?_⟩
  · have hs : i ≫ s W = s A ≫ Δ[0] ◁ i :=
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl
    rw [← Category.assoc, hs, Category.assoc, hg₁, lift_snd_assoc, Category.id_comp]
  · rw [Category.assoc, hg, lift_snd_assoc, Category.id_comp]

/-- Two lifts along an orthogonal map whose restrictions are homotopic are homotopic, by a
homotopy that extends the given one. -/
theorem IsOrth.exists_homotopy {p : W ⟶ C} {i : A ⟶ W} (hi : IsOrth π p i) (l₀ l₁ : W ⟶ R)
    (h₀ : l₀ ≫ π = p) (h₁ : l₁ ≫ π = p) (H : A ⊗ Δ[1] ⟶ R) (hH : H ≫ π = fst _ _ ≫ i ≫ p)
    (hH₀ : ι₀ ≫ H = i ≫ l₀) (hH₁ : ι₁ ≫ H = i ≫ l₁) :
    ∃ K : W ⊗ Δ[1] ⟶ R, ι₀ ≫ K = l₀ ∧ ι₁ ≫ K = l₁ ∧ i ▷ Δ[1] ≫ K = H ∧
      K ≫ π = fst _ _ ≫ p := by
  let N : SSet.{u} := Δ[0] ⊗ Δ[1]
  obtain ⟨e⟩ := exists_hom_bot_tensor (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ((ihom W).obj R)
  let c : (W ⟶ R) → ((Δ[0] : SSet.{u}) ⟶ (ihom W).obj R) := fun l =>
    MonoidalClosed.curry (fst W Δ[0] ≫ l)
  obtain ⟨k, hk₀, hk₁, -⟩ := exists_glueEnds (⊥ : (Δ[0] : SSet.{u}).Subcomplex) e (c l₀) (c l₁)
    (by ext d ⟨x, hx⟩; exact hx.elim) (by ext d ⟨x, hx⟩; exact hx.elim)
  let M : N.Subcomplex :=
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let gM : (M : SSet.{u}) ⊗ W ⟶ R := (β_ _ _).hom ≫ MonoidalClosed.uncurry k
  have hgM : ∀ d y w, gM.app d (y, w) = ((ihom.ev W).app R).app d (w, k.app d y) := fun d y w =>
    congrArg (fun φ : W ⊗ (M : SSet.{u}) ⟶ R => φ.app d (w, y)) (MonoidalClosed.uncurry_eq k)
  have hM₀ : ∀ d y w, y.1.2 = endSimplex d 0 → gM.app d (y, w) = l₀.app d w := fun d y w hy => by
    rw [hgM, hk₀ d y hy]
    exact ev_app_curry _ d w _
  have hM₁ : ∀ d y w, y.1.2 = endSimplex d 1 → gM.app d (y, w) = l₁.app d w := fun d y w hy => by
    rw [hgM, hk₁ d y hy]
    exact ev_app_curry _ d w _
  have hends : ∀ d (y : (M : SSet.{u}).obj d),
      ∃ j : Fin 2, y.1.2 = endSimplex d j := fun d y => by
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 y.2
    · exact exists_eq_endSimplex_of_mem_boundary h
    · exact h.elim
  obtain ⟨g, hg₁, hg₂, hg⟩ := hi M
    (lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ H) gM
    (by rw [Category.assoc, hH, lift_fst_assoc])
    (by
      ext d ⟨y, x⟩
      change π.app d (gM.app d (y, x)) = p.app d x
      obtain ⟨j, hj⟩ := hends d y
      fin_cases j
      · rw [hM₀ d y x hj]
        exact congrArg (fun φ : W ⟶ C => φ.app d x) h₀
      · rw [hM₁ d y x hj]
        exact congrArg (fun φ : W ⟶ C => φ.app d x) h₁)
    (by
      ext d ⟨y, x⟩
      change H.app d (x, y.1.2) = gM.app d (y, i.app d x)
      obtain ⟨j, hj⟩ := hends d y
      fin_cases j
      · rw [hM₀ d y _ hj, show y.1.2 = endSimplex d 0 from hj]
        exact congrArg (fun φ : A ⟶ R => φ.app d x) hH₀
      · rw [hM₁ d y _ hj, show y.1.2 = endSimplex d 1 from hj]
        exact congrArg (fun φ : A ⟶ R => φ.app d x) hH₁)
  let r : W ⊗ Δ[1] ⟶ N ⊗ W :=
    lift (lift (stdSimplex.isTerminalObj₀.from _) (snd _ _)) (fst _ _)
  have hr : ∀ d w (j : Fin 2), g.app d (r.app d (w, endSimplex d j)) =
      gM.app d (⟨((stdSimplex.isTerminalObj₀.from (W ⊗ Δ[1])).app d (w, endSimplex d j),
        endSimplex d j), end_mem_cylinderRim _ d _ j⟩, w) := fun d w j =>
    congrArg (fun φ : (M : SSet.{u}) ⊗ W ⟶ R => φ.app d
      (⟨((stdSimplex.isTerminalObj₀.from (W ⊗ Δ[1])).app d (w, endSimplex d j),
        endSimplex d j), end_mem_cylinderRim _ d _ j⟩, w)) hg₂
  refine ⟨r ≫ g, ?_, ?_, ?_, ?_⟩
  · ext d x
    exact (hr d x 0).trans (hM₀ d _ x rfl)
  · ext d x
    exact (hr d x 1).trans (hM₁ d _ x rfl)
  · have hir : i ▷ Δ[1] ≫ r = lift (lift (stdSimplex.isTerminalObj₀.from _) (snd _ _)) (fst _ _) ≫
        N ◁ i := by
      refine CartesianMonoidalCategory.hom_ext _ _
        (CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl) rfl
    rw [reassoc_of% hir, hg₁]
    rfl
  · rw [Category.assoc, hg, lift_snd_assoc]

/-- For a homotopy with orthogonal components, the end `0` relative to a simplicial subset is
orthogonal. -/
theorem LiftsHomotopiesFromOne.isOrth_unionProd_zero (hπ : LiftsHomotopiesFromOne π)
    (S : B.Subcomplex) (H : B ⊗ Δ[1] ⟶ C)
    (hH : ∀ b : B _⦋0⦌, IsOrth π (lift (SSet.const b) (𝟙 Δ[1]) ≫ H)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) :
    IsOrth π H (S.unionProd (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex)).ι := by
  let Λ : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, 0]
  have hΛ : ∀ d (t : (Λ : SSet.{u}).obj d), t.1 = endSimplex d 0 := fun d t =>
    congrArg (fun φ : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1] => φ.app d t) horn_one_zero_ι
  let e : ∀ Y : SSet.{u}, Y ⊗ (Λ : SSet.{u}) ≅ Y := fun Y =>
    { hom := fst _ _
      inv := lift (𝟙 Y) (SSet.const hornZeroVertex)
      hom_inv_id := by
        refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun q => ?_)
        exact Prod.ext rfl (Subtype.ext (hΛ d q.2).symm)
      inv_hom_id := lift_fst _ _ }
  have he : ∀ Y : SSet.{u}, (e Y).hom ≫ ι₀ = Y ◁ Λ.ι := fun Y => by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun q => ?_)
    change ((q.1, endSimplex d 0) : Y.obj d × (Δ[1] : SSet.{u}).obj d) = (q.1, q.2.1)
    rw [hΛ d q.2]
  have hS : IsOrth π (Subcomplex.unionProd.ι₂ S Λ ≫ (S.unionProd Λ).ι ≫ H) ((S : SSet.{u}) ◁ Λ.ι) := by
    rw [← he]
    refine IsOrth.iso_comp _ (hπ.isOrth_ι₀ _ fun s => ?_)
    rw [Subcomplex.unionProd.ι₂_ι_assoc, lift_whiskerRight_assoc, const_comp]
    exact hH _
  have h₁ : IsOrth π ((S.unionProd Λ).ι ≫ H) (Subcomplex.unionProd.ι₁ S Λ) :=
    IsOrth.of_isPushout (Subcomplex.unionProd.isPushout S Λ) hS
  refine IsOrth.of_comp_left hπ h₁ ?_
  rw [Subcomplex.unionProd.ι₁_ι, ← he]
  exact IsOrth.iso_comp _ (hπ.isOrth_ι₀ H hH)

/-- A vertex from which a simplicial set is contracted along orthogonal edges is orthogonal. -/
theorem LiftsHomotopiesFromOne.isOrth_const_of_contraction (hπ : LiftsHomotopiesFromOne π)
    (p : K ⟶ C) (k₀ : K _⦋0⦌) (φ : K ⊗ Δ[1] ⟶ K) (hφ₀ : ι₀ ≫ φ = SSet.const k₀)
    (hφ₁ : ι₁ ≫ φ = 𝟙 K) (hφk : lift (SSet.const k₀) (𝟙 Δ[1]) ≫ φ = SSet.const k₀)
    (hφ : ∀ k : K _⦋0⦌, IsOrth π (lift (SSet.const k) (𝟙 Δ[1]) ≫ φ ≫ p)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) :
    IsOrth π p (SSet.const k₀ : Δ[0] ⟶ K) := by
  let f : Δ[0] ⟶ K := SSet.const k₀
  let S : K.Subcomplex := Subcomplex.range f
  let Λ : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, 0]
  have hfS : Subcomplex.range (f ≫ ι₁) ≤ S.unionProd Λ := by
    rintro d _ ⟨y, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨y, rfl⟩)
  refine IsOrth.of_retract (i' := (S.unionProd Λ).ι)
    (sA := Subcomplex.lift (f ≫ ι₁) hfS) (rA := stdSimplex.isTerminalObj₀.from _)
    (sW := ι₁) (rW := φ) (stdSimplex.isTerminalObj₀.hom_ext _ _) hφ₁
    (Subcomplex.lift_ι _ _).symm ?_ (hπ.isOrth_unionProd_zero S (φ ≫ p) hφ)
  ext d ⟨⟨k, t⟩, hy⟩
  obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hy
  · have ht : t = endSimplex d 0 :=
      congrArg (fun ψ : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1] => ψ.app d ⟨t, h⟩) horn_one_zero_ι
    subst ht
    exact congrArg (fun ψ : K ⟶ K => ψ.app d k) hφ₀
  · obtain ⟨y, rfl⟩ := h
    exact congrArg (fun ψ : Δ[1] ⟶ K => ψ.app d t) hφk

/-- In a square the edge at the end `1` is orthogonal if the edge at the end `0` and the two
sides are. -/
theorem LiftsHomotopiesFromOne.isOrth_of_square (hπ : LiftsHomotopiesFromOne π)
    (H : Δ[1] ⊗ Δ[1] ⟶ C)
    (hside : ∀ i : Fin 2, IsOrth π (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ H)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]))
    (h₀ : IsOrth π (ι₀ ≫ H) (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) :
    IsOrth π (ι₁ ≫ H) (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  let v : ∀ i : Fin 2, Δ[0] ⟶ Δ[1] := fun i => SSet.const (stdSimplex.obj₀Equiv.symm i)
  let side : Δ[1] ⟶ (Δ[1] ⊗ Δ[1] : SSet.{u}) :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1])
  have : Mono side := mono_of_mono_fac (lift_snd _ _)
  have hι₀ : IsOrth π H (ι₀ : Δ[1] ⟶ Δ[1] ⊗ Δ[1]) := hπ.isOrth_ι₀ H fun k => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    exact hside i
  have e : ∀ i : Fin 2, v i ≫ side = v 0 ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) :=
    fun i => by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [v, side, comp_const]
  have hs : IsOrth π H side := IsOrth.of_comp_left hπ (hside 0) (by
    change IsOrth π H (v 0 ≫ side)
    rw [e]
    exact IsOrth.comp h₀ hι₀)
  refine IsOrth.of_comp_right (j := ι₁) ?_ (hπ.isOrth_ι₁ H)
  change IsOrth π H (v 0 ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
  rw [← e]
  exact IsOrth.comp (hπ.isOrth_const_one _) hs

end InfinityCat
