import Canon.Lemmas.InfinityCat.CartesianAdjunction
import Canon.Lemmas.InfinityCat.CoCartesianTransport

/-!
# Right adjoints of transport in families over a product

Let `X` map to `S × T` by an inner fibration, let `b` be a vertex of `T` and `f : s ⟶ t` an edge
of `S`, and let `F` be transport along `f` by a transformation constant in `T`.  If every object
over `(t, b)` is the target of a Cartesian edge over `(f, id_b)`, then `F` restricted to the
objects over `b` has a right adjoint, with a transformation over `(f, id_b)` whose components are
these edges (Lurie, *Higher topos theory*, Proposition 5.2.2.8 and its dual).

## Main results

* `InfinityCat.exists_adjunction_of_fibre_transport`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S T : SSet.{u}} {q₁ : X ⟶ S} {q₂ : X ⟶ T} [InnerFibration (lift q₁ q₂)]
  {s t : S _⦋0⦌} {f : SSet.Edge s t} {b : T _⦋0⦌}

/-- A transport over an edge has, on the objects over a vertex of the second factor, a right
adjoint given by Cartesian edges. -/
theorem exists_adjunction_of_fibre_transport {H : (fibre q₁ s : SSet.{u}) ⊗ Δ[1] ⟶ X}
    {F : (fibre q₁ s : SSet.{u}) ⟶ fibre q₁ t}
    (hH₁ : H ≫ q₁ = snd _ _ ≫ yonedaEquiv.symm f.edge)
    (hH₂ : H ≫ q₂ = fst _ _ ≫ (fibre q₁ s).ι ≫ q₂)
    (hH₀ : ι₀ ≫ H = (fibre q₁ s).ι) (hF : ι₁ ≫ H = F ≫ (fibre q₁ t).ι)
    (hHc : ∀ x, IsCoCartesianEdge (lift q₁ q₂)
      (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
    (F₁ : (fibre ((fibre q₁ s).ι ≫ q₂) b : SSet.{u}) ⟶ fibre ((fibre q₁ t).ι ≫ q₂) b)
    (hF₁ : F₁ ≫ (fibre ((fibre q₁ t).ι ≫ q₂) b).ι =
      (fibre ((fibre q₁ s).ι ≫ q₂) b).ι ≫ F)
    (hC : Quasicategory (fibre ((fibre q₁ s).ι ≫ q₂) b : SSet.{u}))
    (hD : Quasicategory (fibre ((fibre q₁ t).ι ≫ q₂) b : SSet.{u}))
    (q : (fibre ((fibre q₁ t).ι ≫ q₂) b : SSet.{u}) _⦋0⦌ → X _⦋1⦌)
    (hq₁ : ∀ d, q₁.app _ (q d) = f.edge) (hq₂ : ∀ d, q₂.app _ (q d) = T.σ 0 b)
    (hq₀ : ∀ d, X.δ 0 (q d) = d.1.1)
    (hq : ∀ d, SSet.IsCartesianEdge (lift q₁ q₂) (q d)) :
    ∃ (G : (fibre ((fibre q₁ t).ι ≫ q₂) b : SSet.{u}) ⟶ fibre ((fibre q₁ s).ι ≫ q₂) b)
      (h : (fibre ((fibre q₁ t).ι ≫ q₂) b : SSet.{u}) ⊗ Δ[1] ⟶ X),
      Nonempty (Adjunction (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) (InducedCategory.homMk F₁)
        (InducedCategory.homMk G)) ∧
      h ≫ q₁ = snd _ _ ≫ yonedaEquiv.symm f.edge ∧ h ≫ q₂ = SSet.const b ∧
      ι₀ ≫ h = G ≫ (fibre ((fibre q₁ s).ι ≫ q₂) b).ι ≫ (fibre q₁ s).ι ∧
      ι₁ ≫ h = (fibre ((fibre q₁ t).ι ≫ q₂) b).ι ≫ (fibre q₁ t).ι ∧
      ∀ d, yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ h) = q d := by
  have hb : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌, (SSet.const b : Δ[1] ⟶ T).app _ x = b := fun _ => by
    simp [SimplexCategory.const_eq_id]
  let e : (Δ[1] : SSet.{u}) ⟶ S ⊗ T := lift (yonedaEquiv.symm f.edge) (SSet.const b)
  have he₀ : e.app _ (stdSimplex.obj₀Equiv.symm 0) = (s, b) :=
    Prod.ext ((yonedaEquiv_symm_app_zero _).trans f.src_eq) (hb _)
  have he₁ : e.app _ (stdSimplex.obj₀Equiv.symm 1) = (t, b) :=
    Prod.ext ((yonedaEquiv_symm_app_one _).trans f.tgt_eq) (hb _)
  have he : yonedaEquiv e = (f.edge, T.σ 0 b) :=
    Prod.ext (yonedaEquiv.apply_symm_apply _) (yonedaEquiv_const_one _)
  have hlift : ∀ (r : S _⦋0⦌) {K : SSet.{u}} (g : K ⟶ X), g ≫ lift q₁ q₂ = SSet.const (r, b) →
      ∃ g', g' ≫ (fibre ((fibre q₁ r).ι ≫ q₂) b).ι ≫ (fibre q₁ r).ι = g := by
    intro r K g hg
    have h₁ : g ≫ q₁ = SSet.const r := by
      rw [← lift_fst q₁ q₂, reassoc_of% hg]
      exact const_comp _ _
    have h₂ : g ≫ q₂ = SSet.const b := by
      rw [← lift_snd q₁ q₂, reassoc_of% hg]
      exact const_comp _ _
    exact ⟨Subcomplex.lift (Subcomplex.lift g (range_le_fibre q₁ r g h₁)) (range_le_fibre _ _ _
      (by rw [Subcomplex.lift_ι_assoc, h₂])), by rw [Subcomplex.lift_ι_assoc, Subcomplex.lift_ι]⟩
  have hincl : ∀ r : S _⦋0⦌, ((fibre ((fibre q₁ r).ι ≫ q₂) b).ι ≫ (fibre q₁ r).ι) ≫ lift q₁ q₂ =
      SSet.const (r, b) := by
    intro r
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, fibre_ι_comp, comp_const]
      exact (const_comp (Y := S ⊗ T) (r, b) (fst S T)).symm
    · rw [Category.assoc, lift_snd, Category.assoc, fibre_ι_comp]
      exact (const_comp (Y := S ⊗ T) (r, b) (snd S T)).symm
  obtain ⟨G, h, hadj, hhp, hh₀, hh₁, hhd⟩ := exists_adjunction_of_isCartesianEdge
    (p := lift q₁ q₂) (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) e
    ((fibre ((fibre q₁ s).ι ≫ q₂) b).ι ≫ (fibre q₁ s).ι)
    (fun g hg => hlift s g (hg.trans (congrArg SSet.const he₀)))
    ((fibre ((fibre q₁ t).ι ≫ q₂) b).ι ≫ (fibre q₁ t).ι)
    ((hincl t).trans (congrArg SSet.const he₁.symm))
    (fun g hg => hlift t g (hg.trans (congrArg SSet.const he₁)))
    (InducedCategory.homMk F₁) ((fibre ((fibre q₁ s).ι ≫ q₂) b).ι ▷ Δ[1] ≫ H)
    ⟨by
      rw [Equiv.symm_apply_apply]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, hH₁, whiskerRight_snd_assoc, e]
      · simp only [Category.assoc, lift_snd, hH₂, whiskerRight_fst_assoc, fibre_ι_comp, e,
          comp_const],
      fun x => by
        have := hHc ((fibre ((fibre q₁ s).ι ≫ q₂) b).ι.app _ x)
        rwa [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, const_comp]⟩
    (by rw [ι₀_comp_assoc, hH₀])
    (by rw [ι₁_comp_assoc, hF, ← Category.assoc, ← hF₁]; rfl)
    q (fun d => (Prod.ext (hq₁ d) (hq₂ d)).trans he.symm) hq₀ hq
  refine ⟨G.hom, h, hadj, ?_, ?_, hh₀, hh₁, hhd⟩
  · refine (congrArg (h ≫ ·) (lift_fst q₁ q₂).symm).trans ?_
    rw [reassoc_of% hhp, lift_fst]
  · refine (congrArg (h ≫ ·) (lift_snd q₁ q₂).symm).trans ?_
    rw [reassoc_of% hhp, lift_snd, comp_const]

end InfinityCat
