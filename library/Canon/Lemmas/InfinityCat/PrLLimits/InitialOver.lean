import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.Lemmas.InfinityCat.PrLDuality.CylinderMaps
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.StronglyInitialExtension

/-!
# Vertices of comma objects and pullbacks that are initial over a projection

A vertex initial over a projection `M ⟶ A` behaves like the value at its image of a left adjoint
of the projection: it is how generators of `A` give generators of `M`. Here are the sources of
such vertices needed for limits of presentable infinity-categories.

* In the arrows out of the values of `F : C ⟶ D` an arrow out of an initial object with initial
  image is initial over `D`.
* Vertices initial over a map are kept by base change, compose, and in a product are the tuples
  whose other coordinates are initial.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D M P B : SSet.{u}}

/-- A vertex initial over `g` that is carried to one initial over `f` is initial over the
composite. -/
theorem IsInitialOver.comp {g : M ⟶ P} {f : P ⟶ B} {v : M _⦋0⦌} (hg : IsInitialOver g v)
    (hf : IsInitialOver f (g.app _ v)) : IsInitialOver (g ≫ f) v := by
  intro n σ τ h hv
  obtain ⟨l, hl, hlf⟩ := hf n (σ ≫ g) τ (by rw [Category.assoc, h])
    (congrArg (g.app _) hv)
  obtain ⟨L, hL, hLg⟩ := hg n σ l hl.symm hv
  exact ⟨L, hL, by rw [← Category.assoc, hLg, hlf]⟩

/-- Base change: a vertex of a pullback over a vertex initial over the map that is pulled back is
initial over the other projection. -/
theorem IsInitialOver.of_isPullback {a : P ⟶ M} {b : P ⟶ C} {f : M ⟶ B} {g : C ⟶ B}
    (sq : IsPullback a b f g) {v : P _⦋0⦌} (h : IsInitialOver g (b.app _ v)) :
    IsInitialOver a v := by
  intro n σ τ hστ hv
  obtain ⟨l, hl, hlg⟩ := h n (σ ≫ b) (τ ≫ f)
    (by rw [Category.assoc, ← sq.w, ← Category.assoc, hστ, Category.assoc])
    (congrArg (b.app _) hv)
  refine ⟨sq.lift τ l hlg.symm, sq.hom_ext ?_ ?_, sq.lift_fst _ _ _⟩
  · rw [Category.assoc, sq.lift_fst, hστ]
  · rw [Category.assoc, sq.lift_snd, hl]

/-- A vertex with strongly initial other coordinates is initial over a coordinate. -/
theorem IsInitialOver.of_isLimit_fan {ι : Type*} {Z : ι → SSet.{u}} (c : Limits.Fan Z)
    (hc : Limits.IsLimit c) (i : ι) {v : c.pt _⦋0⦌}
    (hv : ∀ j, j ≠ i → IsStronglyInitial ((c.proj j).app _ v)) :
    IsInitialOver (c.proj i) v := by
  intro n σ τ hστ h0
  have key : ∀ j, ∃ l : Δ[n + 1] ⟶ Z j, ∂Δ[n + 1].ι ≫ l = σ ≫ c.proj j ∧
      ∀ e : j = i, l = τ ≫ eqToHom (congrArg Z e.symm) := fun j => by
    by_cases e : j = i
    · subst e
      exact ⟨τ, hστ.symm, fun _ => by simp⟩
    · obtain ⟨l, hl⟩ := hv j e n (σ ≫ c.proj j) (congrArg ((c.proj j).app _) h0)
      exact ⟨l, hl, fun e' => absurd e' e⟩
  choose l hl hi using key
  refine ⟨Limits.Fan.IsLimit.lift hc l, Limits.Fan.IsLimit.hom_ext hc _ _ fun j => ?_, ?_⟩
  · rw [Category.assoc, Limits.Fan.IsLimit.fac, hl]
  · rw [Limits.Fan.IsLimit.fac, hi i rfl, eqToHom_refl, Category.comp_id]

namespace arrowsFrom

variable {F : C ⟶ D}

/-- An arrow out of an initial object whose image is initial is initial over the target: it is the
value at the target of the left adjoint of `π`. -/
theorem isInitialOver_π_of_isStronglyInitial {v : (arrowsFrom F) _⦋0⦌}
    (hC : IsStronglyInitial ((base F).app _ v))
    (hD : IsStronglyInitial (F.app _ ((base F).app _ v))) : IsInitialOver (π F) v := by
  intro n σ τ hστ hv
  obtain ⟨g, hg⟩ := hC n (σ ≫ base F) (congrArg ((base F).app _) hv)
  let G : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ D := (β_ _ _).hom ≫ homotopy σ
  obtain ⟨f, hf₀, hf₁, hfG⟩ := HomInitial.exists_glue_ends (∂Δ[n + 1] : Subcomplex.{u} _) G
    (g ≫ F) τ
    (by rw [← Category.assoc _ g, hg, ← ι₀_homotopy]; ext m z; rfl)
    (by rw [← hστ, ← ι₁_homotopy]; ext m z; rfl)
  let U : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd (∂Δ[n + 1] : Subcomplex.{u} _)
  have hU : ∀ b : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ U.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (by rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; exact Set.mem_univ _))
  obtain ⟨k, hk⟩ := hD.exists_extension U hU f fun m b hb hbU => by
    have hs : Function.Surjective (stdSimplex.asOrderHom b.1) ∧
        Function.Surjective (stdSimplex.asOrderHom b.2) := by
      constructor <;> by_contra h <;> apply hbU <;> apply (Subcomplex.mem_unionProd_iff _ _ _).2
      · exact Or.inr h
      · exact Or.inl h
    obtain ⟨l₁, hl₁⟩ := hs.1 0
    obtain ⟨l₂, hl₂⟩ := hs.2 0
    have e : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b =
        (endSimplex (op ⦋0⦌) 0, (boundaryVertex n 0).1) := by
      refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) (SSet.stdSimplex.ext _ _ fun i => ?_)
      · exact le_antisymm (((stdSimplex.asOrderHom b.1).monotone (Fin.zero_le l₁)).trans hl₁.le)
          (Fin.zero_le _)
      · exact le_antisymm (((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le l₂)).trans hl₂.le)
          (Fin.zero_le _)
    refine (hf₀ _ _ (congrArg Prod.fst e)).trans ?_
    refine (congrArg (fun z => (g ≫ F).app (op ⦋0⦌) z) (congrArg Prod.snd e)).trans ?_
    have := congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C =>
      F.app _ (φ.app (op ⦋0⦌) (boundaryVertex n 0))) hg
    exact this.trans (congrArg (fun z => F.app _ ((base F).app _ z)) hv)
  have hk₀ : ∀ d (z : (Δ[n + 1] : SSet.{u}).obj d),
      k.app d (endSimplex d 0, z) = (g ≫ F).app d z := fun d z => by
    have hm : ((endSimplex d 0, z) : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).obj d) ∈ U.obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
    exact (congrArg (fun φ => φ.app d ⟨_, hm⟩) hk).trans (hf₀ d _ rfl)
  have hk₁ : ∀ d (z : (Δ[n + 1] : SSet.{u}).obj d),
      k.app d (endSimplex d 1, z) = τ.app d z := fun d z => by
    have hm : ((endSimplex d 1, z) : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).obj d) ∈ U.obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
    exact (congrArg (fun φ => φ.app d ⟨_, hm⟩) hk).trans (hf₁ d _ rfl)
  refine ⟨mk g ((β_ _ _).hom ≫ k) ?_, hom_ext ?_ ?_, ?_⟩
  · ext d z
    exact hk₀ d z
  · rw [Category.assoc, mk_base, hg]
  · rw [homotopy_comp, homotopy_mk]
    ext d ⟨z, t⟩
    exact (congrArg (fun φ => φ.app d ⟨(t, z.1), (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl z.2)⟩) hk).trans (hfG d _ z.2)
  · rw [← ι₁_homotopy, homotopy_mk]
    ext d z
    exact hk₁ d z

end arrowsFrom

end InfinityCat
