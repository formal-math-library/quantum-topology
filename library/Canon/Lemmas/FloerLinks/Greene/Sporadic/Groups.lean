/-
Primitive curves and surjectivity from the words of loops in the plane without two points.
-/
import Canon.Knot.DoublyPrimitive
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Reading
import Canon.Lemmas.Manifold3.HandlebodyTwoGenerators
import Canon.Lemmas.Manifold3.SmoothHandlebody

/-!
# Groups of handlebodies of genus two from readings

A map of a handlebody of genus two to the plane without two points gives every loop a word in the
free group of rank two.  If the words of some loops at one point generate, turned by an
automorphism, then the reading is an isomorphism at every point.  So a knot whose loop reads a
conjugate of a primitive word is primitive, and when such loops miss the knot on the surface, the
surface off the knot carries the group of the handlebody.

## Main results

* `readingHom_bijective`: the reading is bijective once words of loops generate.
* `isPrimitiveCurve_of_reading`: primitivity of a knot from its word.
* `surjective_of_reading`: surjectivity from the words of loops of the surface off the knot.
-/

open Set Metric Manifold3 Surface Surface.PointPush
open scoped unitInterval Manifold

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid

variable {X : Type*} [TopologicalSpace X] (f : C(X, ↥twicePuncturedPlane))

/-- The word of a loop, backwards so as to respect the product of the fundamental group. -/
def readingHom (x : X) : FundamentalGroup X x →* FreeGroup (Fin 2) where
  toFun := Quotient.lift (fun γ : Path x x => (reading (γ.map f.continuous))⁻¹)
    fun _ _ h => congrArg (·⁻¹) (reading_congr (Path.Homotopic.map h f))
  map_one' := by
    show (reading ((Path.refl x).map f.continuous))⁻¹ = 1
    rw [inv_eq_one, show (Path.refl x).map f.continuous = Path.refl (f x) from Path.ext rfl,
      reading_refl]
  map_mul' p q := by
    induction p using Quotient.inductionOn with | _ γ
    induction q using Quotient.inductionOn with | _ δ
    show (reading ((δ.trans γ).map f.continuous))⁻¹ =
      (reading (γ.map f.continuous))⁻¹ * (reading (δ.map f.continuous))⁻¹
    rw [Path.map_trans, reading_trans, mul_inv_rev]

/-- The reading homomorphism on the class of a loop. -/
theorem readingHom_mk {x : X} (γ : Path x x) :
    readingHom f x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      (reading (γ.map f.continuous))⁻¹ :=
  rfl

/-- Loops move along a path with their words conjugated by its word. -/
theorem exists_loop_conj {x y : X} (p : Path x y) (γ : Path y y) :
    ∃ δ : Path x x, reading (δ.map f.continuous) =
      MulAut.conj (reading (p.map f.continuous)) (reading (γ.map f.continuous)) :=
  ⟨(p.trans γ).trans p.symm, by
    rw [Path.map_trans, Path.map_trans, reading_trans, reading_trans, ← Path.map_symm,
      reading_symm, MulAut.conj_apply]⟩

/-- The reading is onto once the words of some loops generate, turned by an automorphism. -/
theorem readingHom_surjective {x : X} {S : Set (FreeGroup (Fin 2))} (hS : Subgroup.closure S = ⊤)
    (ψ : MulAut (FreeGroup (Fin 2)))
    (h : ∀ g ∈ S, ∃ γ : Path x x, reading (γ.map f.continuous) = ψ g) :
    Function.Surjective (readingHom f x) := by
  refine MonoidHom.range_eq_top.1 (eq_top_iff.2 fun g _ => ?_)
  have hle : (Subgroup.closure S).map ψ.toMonoidHom ≤ (readingHom f x).range := by
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    intro a ha
    obtain ⟨γ, hγ⟩ := h a ha
    refine Subgroup.mem_comap.2 ((inv_mem_iff (H := (readingHom f x).range)).1
      ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ), ?_⟩)
    rw [readingHom_mk f γ, hγ]
    rfl
  exact hle ⟨ψ.symm g, hS ▸ Subgroup.mem_top _, ψ.apply_symm_apply g⟩

variable {H : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (φ : C(↥H, ↥twicePuncturedPlane))

/-- In a handlebody of genus two a reading is bijective at every point once the words of some
loops at one point generate. -/
theorem readingHom_bijective (hH : IsSmoothHandlebody 2 H) {x : H}
    {S : Set (FreeGroup (Fin 2))} (hS : Subgroup.closure S = ⊤) (ψ : MulAut (FreeGroup (Fin 2)))
    (h : ∀ g ∈ S, ∃ γ : Path x x, reading (γ.map φ.continuous) = ψ g) (y : H) :
    Function.Bijective (readingHom φ y) := by
  obtain ⟨q, hq⟩ := hH.isPathConnected.joinedIn y y.2 x x.2
  let p : Path y x :=
    { toFun := fun t => ⟨q t, hq t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  have hs : Function.Surjective (readingHom φ y) := by
    refine readingHom_surjective φ hS (MulAut.conj (reading (p.map φ.continuous)) * ψ)
      fun g hg => ?_
    obtain ⟨γ, hγ⟩ := h g hg
    obtain ⟨δ, hδ⟩ := exists_loop_conj φ p γ
    exact ⟨δ, by rw [hδ, hγ, MulAut.mul_apply]⟩
  refine ⟨?_, hs⟩
  obtain ⟨e, he⟩ := exists_surjective_freeGroup_two hH y
  intro a b hab
  obtain ⟨u, rfl⟩ := he a
  obtain ⟨v, rfl⟩ := he b
  exact congrArg e
    (FreeGroup.injective_of_surjective_endomorphism (f := (readingHom φ y).comp e) (hs.comp he) hab)

/-- **A knot whose word is conjugate to a primitive word is primitive.** -/
theorem isPrimitiveCurve_of_reading (hH : IsSmoothHandlebody 2 H)
    {k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hk : ∀ t, k 0 t ∈ H)
    {x : H} {S : Set (FreeGroup (Fin 2))} (hS : Subgroup.closure S = ⊤)
    (ψ : MulAut (FreeGroup (Fin 2)))
    (h : ∀ g ∈ S, ∃ γ : Path x x, reading (γ.map φ.continuous) = ψ g)
    {g : FreeGroup (Fin 2)} (hg : ∃ v, Subgroup.closure {g, v} = ⊤)
    (θ : MulAut (FreeGroup (Fin 2)))
    (hword : reading ((curveLoop H k hk).map φ.continuous) = θ g) :
    IsPrimitiveCurve H k := by
  obtain ⟨v, hv⟩ := hg
  refine ⟨hk, ?_⟩
  set lift : FreeGroup (Fin 2) →* FreeGroup (Fin 2) := FreeGroup.lift ![(θ g)⁻¹, (θ v)⁻¹] with hl
  have hls : Function.Surjective lift := by
    refine MonoidHom.range_eq_top.1 (eq_top_iff.2 fun a _ => ?_)
    have hle : (Subgroup.closure {g, v}).map θ.toMonoidHom ≤ lift.range := by
      rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      rintro b (rfl | rfl) <;>
        refine Subgroup.mem_comap.2 ((inv_mem_iff (H := lift.range)).1 ?_)
      · exact ⟨FreeGroup.of 0, by simp [hl]⟩
      · exact ⟨FreeGroup.of 1, by simp [hl]⟩
    exact hle ⟨θ.symm a, hv ▸ Subgroup.mem_top _, θ.apply_symm_apply a⟩
  let e := MulEquiv.ofBijective lift ⟨FreeGroup.injective_of_surjective_endomorphism hls, hls⟩
  set base : H := ⟨k 0 0, hk 0⟩
  obtain ⟨b, hb⟩ := (readingHom_bijective φ hH hS ψ h base).2 (lift (FreeGroup.of 1))
  obtain ⟨E, hE⟩ := exists_surjective_freeGroup_two hH base
  refine IsFreeGroup.isPrimitiveElement_of_surjective hE
    (f := e.symm.toMonoidHom.comp (readingHom φ base)) (b := b) ?_ ?_
  · rw [MonoidHom.comp_apply, readingHom_mk φ (curveLoop H k hk), hword]
    exact (MulEquiv.symm_apply_eq e).2 (by simp [e, hl])
  · rw [MonoidHom.comp_apply, hb]
    exact (MulEquiv.symm_apply_eq e).2 rfl

/-- **Loops of the surface off a knot whose words generate carry the group of the handlebody.** -/
theorem surjective_of_reading (hH : IsSmoothHandlebody 2 H)
    {k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hsub : frontier H \ k.carrier ⊆ H) (x : ↥(frontier H \ k.carrier))
    {S : Set (FreeGroup (Fin 2))} (hS : Subgroup.closure S = ⊤) (ψ : MulAut (FreeGroup (Fin 2)))
    (h : ∀ g ∈ S, ∃ γ : Path x x,
      reading ((γ.map (continuous_inclusion hsub)).map φ.continuous) = ψ g) :
    ∃ (hsub : frontier H \ k.carrier ⊆ H) (x : ↥(frontier H \ k.carrier)),
      Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(↥(frontier H \ k.carrier), H)) x) := by
  refine ⟨hsub, x, ?_⟩
  set i : C(↥(frontier H \ k.carrier), H) := ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  have hs : Function.Surjective (readingHom (φ.comp i) x) := readingHom_surjective _ hS ψ h
  have hinj := (readingHom_bijective φ hH hS ψ (x := i x) (fun g hg => by
    obtain ⟨γ, hγ⟩ := h g hg
    exact ⟨γ.map i.continuous, hγ⟩) (i x)).1
  intro a
  obtain ⟨c, hc⟩ := hs (readingHom φ (i x) a)
  refine ⟨c, hinj (Eq.trans ?_ hc)⟩
  induction c using Quotient.inductionOn with | _ γ
  rfl

end FloerLinks.Greene.Sporadic

end
