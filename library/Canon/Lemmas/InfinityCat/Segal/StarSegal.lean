import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.Segal.StarSections
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# The Segal condition as extension of marked maps

Let `w` be a map of the star with `n` rays to the base of a coCartesian fibration.  If the
functors associated to the rays exhibit the fibre at the centre as the product of the fibres at
the leaves, evaluation of the coCartesian sections over `w` at the leaves is a trivial fibration.
So marked maps extend stably from the leaves, and from the centre, to the star.

## Main results

* `InfinityCat.Star.trivialFibrations_evalLeaves`
* `InfinityCat.Star.isStablyExtendable_centre`, `InfinityCat.Star.isStablyExtendable_leaves`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MorphismProperty

namespace InfinityCat

namespace Star

variable {n : ℕ} {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S} {w : Star.{u} n ⟶ S}

/-- If the functors associated to the rays have a product that is an equivalence, evaluation at
the leaves is a trivial fibration. -/
theorem trivialFibrations_evalLeaves (hp : IsCoCartesianFibration p)
    (G : ∀ i, (fibre p (w.app _ (centre n)) : SSet.{u}) ⟶ fibre p (w.app _ (leaf i)))
    (hG : ∀ i, IsAssociatedFunctor p ((rayEdge i).map w) (G i))
    (hE : IsEquivalence (Pi.lift G)) : trivialFibrations (evalLeaves p w) := by
  have := hp.1
  have := innerFibration_evalLeaves (w := w) hp.1
  have : Quasicategory (sections p w) := quasicategory_coCartesianSections_point p _
  have hev := trivialFibrations_evalVertex_centre (w := w) hp
  choose h hh hh₀ hh₁ using hG
  let φ := desc (fibre p (w.app _ (centre n))).ι h hh₀
  have hray : ∀ i, alongRay φ i = h i := ray_desc _ h hh₀
  have hwray : ∀ i, SSet.yonedaEquiv.symm ((rayEdge i).map w).edge = ray i ≫ w := fun i =>
    SSet.yonedaEquiv.injective (by
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl)
  obtain ⟨s, hs⟩ := exists_sections_hom hp.1 φ
    (comp_eq_fst_comp (by rw [centre_desc, fibre_ι_comp])
      fun i => by rw [hray, (hh i).1, hwray])
    fun i t => (hray i).symm ▸ (hh i).2 t
  have hs₀ : s ≫ evalVertex p w (centre n) = 𝟙 _ := by
    rw [← cancel_mono (fibre p _).ι, Category.assoc, comp_evalVertex_ι, hs, centre_desc,
      Category.id_comp]
  have hs₁ : s ≫ evalLeaves p w = Pi.lift G := Pi.hom_ext _ _ fun i => by
    rw [evalLeaves, Category.assoc, Pi.lift_π, Pi.lift_π, ← cancel_mono (fibre p _).ι,
      Category.assoc, comp_evalVertex_ι, hs, ← ι₁_alongRay, hray, hh₁]
  have he : IsEquivalence (evalVertex p w (centre n)) :=
    isEquivalence_of_trivialFibration _ fun m => hev _ (monomorphisms.infer_property _)
  have hnat : AreNaturallyEquivalent (evalVertex p w (centre n) ≫ Pi.lift G) (evalLeaves p w) := by
    have := (areNaturallyEquivalent_of_comp_eq hev (f := evalVertex p w (centre n) ≫ s) (g := 𝟙 _)
      (by rw [Category.assoc, hs₀, Category.comp_id, Category.id_comp])).comp_right (evalLeaves p w)
    rwa [Category.assoc, hs₁, Category.id_comp] at this
  have hequiv := (he.comp hE).of_areNaturallyEquivalent hnat
  have hlift : (monomorphisms SSet.{u}).rlp (evalLeaves p w) := by
    rw [rlp_monomorphisms]
    rintro A B _ ⟨m⟩
    refine ⟨fun {a τ} sq => ?_⟩
    obtain ⟨σ, hσ₁, hσ₂⟩ := hequiv.exists_lift_boundary
      (fun x e he hi => exists_lift_invertible hp.1 x e he hi) a τ sq.w
    exact ⟨⟨⟨σ, hσ₁, hσ₂⟩⟩⟩
  exact hlift

/-- The union of vertices of the star. -/
abbrev points {I : Type} (v : I → (Star.{u} n) _⦋0⦌) : (Star.{u} n).Subcomplex :=
  ⨆ j, Subcomplex.ofSimplex (v j)

/-- Marked maps extend stably from a set of vertices if the evaluations there lift against
monomorphisms. -/
theorem isStablyExtendable_of_lifts (hp : InnerFibration p) {I : Type}
    (v : I → (Star.{u} n) _⦋0⦌)
    (hlift : ∀ (T : SSet.{u}) (T' : T.Subcomplex) (a : (T' : SSet.{u}) ⟶ sections p w)
      (b : ∀ j, T ⟶ (fibre p (w.app _ (v j)) : SSet.{u})),
      (∀ j, a ≫ evalVertex p w (v j) = T'.ι ≫ b j) →
      ∃ l : T ⟶ sections p w, T'.ι ≫ l = a ∧ ∀ j, l ≫ evalVertex p w (v j) = b j) :
    IsStablyExtendable p (points v) Set.univ w := by
  intro T T' f hf hfM
  let u := Subcomplex.unionProd.ι₁ (points v) T' ≫ f
  have hu : u ≫ p = fst _ _ ≫ w := by
    rw [Category.assoc, hf, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_fst_assoc]
  obtain ⟨a, ha⟩ := exists_sections_hom hp u hu fun i t => by
    rw [component_alongRay]
    change IsCoCartesianEdge p (f.app _ _)
    exact hfM _ (Or.inl ⟨Set.mem_univ _, t.1, rfl⟩)
  have hmem : ∀ j, Subcomplex.range (lift (SSet.const (v j)) (𝟙 T)) ≤ (points v).unionProd T' :=
    fun j => by
      rintro Δ _ ⟨t, rfl⟩
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)
      exact le_iSup (fun j => Subcomplex.ofSimplex (v j)) j Δ
        ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, rfl⟩)
  let b (j : I) : T ⟶ (fibre p (w.app _ (v j)) : SSet.{u}) :=
    Subcomplex.lift (Subcomplex.lift (lift (SSet.const (v j)) (𝟙 T)) (hmem j) ≫ f)
      (range_le_fibre p _ _ (by
        rw [Category.assoc, hf, Subcomplex.lift_ι_assoc, lift_fst_assoc, const_comp]))
  obtain ⟨l, hl, hlb⟩ := hlift T T' a b fun j => by
    rw [← cancel_mono (fibre p _).ι, Category.assoc, comp_evalVertex_ι, ha, Category.assoc,
      Subcomplex.lift_ι]
    rfl
  refine ⟨family l, ?_, family_comp l, ?_⟩
  · apply (Subcomplex.unionProd.isPushout (points v) T').hom_ext
    · rw [Subcomplex.unionProd.ι₁_ι_assoc, ← family_precomp, hl, ha]
    · rw [Subcomplex.unionProd.ι₂_ι_assoc]
      ext Δ ⟨⟨x, hx⟩, t⟩
      obtain ⟨j, hj⟩ : ∃ j, x ∈ (Subcomplex.ofSimplex (v j)).obj Δ := by
        simpa [points, Subfunctor.iSup_obj] using hx
      obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hj
      obtain rfl : θ = SimplexCategory.const _ _ 0 := Subsingleton.elim _ _
      have hx' : (lift (SSet.const (v j)) (𝟙 T)).app Δ t = (x, t) := Prod.ext hθ rfl
      have key : lift (SSet.const (v j)) (𝟙 T) ≫ family l =
          Subcomplex.lift (lift (SSet.const (v j)) (𝟙 T)) (hmem j) ≫ f := by
        rw [← comp_evalVertex_ι, reassoc_of% hlb j, Subcomplex.lift_ι]
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app key Δ) t
      simp only [NatTrans.comp_app_apply] at h
      change (family l).app Δ (x, t) = f.app Δ ⟨(x, t), _⟩
      have hsub : ∀ (y : (Star.{u} n ⊗ T).obj Δ) hy, y = (x, t) →
          f.app Δ ⟨y, hy⟩ = f.app Δ ⟨(x, t), Subcomplex.mem_unionProd_iff _ _ _ |>.2
            (Or.inr hx)⟩ := fun y hy e => by subst e; rfl
      exact ((congrArg (fun z => (family l).app Δ z) hx').symm.trans h).trans (hsub _ _ hx')
  · rintro ⟨e, t⟩ (⟨-, y, hy⟩ | ⟨h, -⟩)
    · obtain rfl : t = T.σ 0 y := hy
      change IsCoCartesianEdge p ((familiesMap p _).app _ (e, l.app _ (T.σ 0 y)))
      rw [σ_naturality_apply]
      exact isCoCartesianEdge_familiesMap e _
    · exact absurd h (Set.notMem_empty _)

/-- Marked maps extend stably from the centre. -/
theorem isStablyExtendable_centre (hp : IsCoCartesianFibration p) (w : Star.{u} n ⟶ S) :
    IsStablyExtendable p (points fun _ : Unit => centre n) Set.univ w :=
  isStablyExtendable_of_lifts hp.1 _ fun T T' a b h => by
    have := trivialFibrations_evalVertex_centre (w := w) hp T'.ι (monomorphisms.infer_property _)
    have sq : CommSq a T'.ι (evalVertex p w (centre n)) (b ()) := ⟨h ()⟩
    exact ⟨sq.lift, sq.fac_left, fun _ => sq.fac_right⟩

/-- Marked maps extend stably from the leaves under the Segal condition. -/
theorem isStablyExtendable_leaves (hp : IsCoCartesianFibration p)
    (G : ∀ i, (fibre p (w.app _ (centre n)) : SSet.{u}) ⟶ fibre p (w.app _ (leaf i)))
    (hG : ∀ i, IsAssociatedFunctor p ((rayEdge i).map w) (G i))
    (hE : IsEquivalence (Pi.lift G)) : IsStablyExtendable p (points leaf) Set.univ w :=
  isStablyExtendable_of_lifts hp.1 _ fun T T' a b h => by
    have := trivialFibrations_evalLeaves hp G hG hE T'.ι (monomorphisms.infer_property _)
    have sq : CommSq a T'.ι (evalLeaves p w) (Pi.lift b) := ⟨Pi.hom_ext _ _ fun i => by
      rw [evalLeaves, Category.assoc, Category.assoc, Pi.lift_π, Pi.lift_π, h i]⟩
    refine ⟨sq.lift, sq.fac_left, fun i => ?_⟩
    rw [← Pi.lift_π (fun i => evalVertex p w (leaf i)) i, ← Category.assoc]
    exact (sq.fac_right =≫ Pi.π _ i).trans (Pi.lift_π b i)

end Star

end InfinityCat
