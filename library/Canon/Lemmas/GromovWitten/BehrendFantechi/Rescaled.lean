/-
Natural representations on which the torus acts through a multiplication.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.ActionFibres
import Canon.Lemmas.GromovWitten.FixedMaps.DefBundle
import Canon.Lemmas.GromovWitten.FixedMaps.SectionBundle

/-!
# Torus bundles with multiplied weights

The torus may act on a vector through the multiplication by a number.  This multiplies the weights
of torus bundles.  The bundles of the cohomology of the fixed stable maps and of the deformations
and automorphisms of their domains have weights proportional to the speed of the torus.

## Main definition

* `GromovWitten.FixedMaps.NaturalRepresentation.rescale`

## Main result

* `GromovWitten.FixedMaps.TorusBundle.HasFibres.rescale`
-/

open GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

namespace TorusBundle

variable {V : Type} {g n : V → ℕ} (B B' : TorusBundle g n) (s : ℂ)

theorem rescale_pi {κ : Type} [Fintype κ] (B : κ → TorusBundle g n) :
    (pi B).rescale s = pi fun k => (B k).rescale s :=
  rfl

theorem rescale_sum : (B.sum B').rescale s = (B.rescale s).sum (B'.rescale s) :=
  (rescale_pi s _).trans (congrArg pi (funext fun b => by cases b <;> rfl))

theorem rescale_single (v : V) {ι : Type} [Fintype ι] (E : CurveBundle (g v) (n v) fun _ : ι => 1)
    (a : ℂ) : (single v E a : TorusBundle g n).rescale s = single v E (s * a) :=
  rfl

/-- The Euler class of the moving part. -/
theorem eulerClass_moving_rescale {s : ℂ} (hs : s ≠ 0) (hg : ∀ v, 2 < 2 * g v + n v) :
    (B.moving.rescale s).eulerClass hg = (B.rescale s).moving.eulerClass hg := by
  classical
  refine ((B.rescale s).eulerClass_restrict hg fun i => B.weight i ≠ 0).trans
    (Eq.trans ?_ ((B.rescale s).eulerClass_restrict hg _).symm)
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : B.weight i = 0
  · exact (if_neg (not_not.2 hi)).trans (if_neg (not_not.2 (mul_eq_zero_of_right s hi))).symm
  · exact (if_pos hi).trans (if_pos (mul_ne_zero hs hi)).symm

end TorusBundle

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

theorem frameWeight_mul (s t w : ℂ) (l : ℤ) (b : Bool) :
    s * frameWeight t w l b = frameWeight (s * t) (s * w) l b := by
  rw [frameWeight, frameWeight]
  split_ifs <;> ring

theorem endWeight_mul (s t : ℂ) (x : Fin e × Bool) :
    s * endWeight Γ t x = endWeight Γ (s * t) x := by
  rw [endWeight, endWeight]
  split_ifs <;> ring

theorem rescale_sectionBundle (s t w : ℂ) (l : ℤ) :
    (sectionBundle Γ m t w l).rescale s = sectionBundle Γ m (s * t) (s * w) l := by
  simp only [sectionBundle, TorusBundle.rescale_sum, TorusBundle.rescale_pi,
    TorusBundle.rescale_single, frameWeight_mul, mul_sub, mul_left_comm s, mul_div_assoc]

theorem rescale_defBundle (s t : ℂ) : (defBundle Γ m t).rescale s = defBundle Γ m (s * t) := by
  simp only [defBundle, TorusBundle.rescale_sum, TorusBundle.rescale_pi,
    TorusBundle.rescale_single, endWeight_mul, Finset.mul_sum]

theorem rescale_autBundle (s t : ℂ) : (autBundle Γ m t).rescale s = autBundle Γ m (s * t) := by
  simp only [autBundle, TorusBundle.rescale_pi, TorusBundle.rescale_single, endWeight_mul]

theorem rescale_tangentObstruction (s t : ℂ) :
    (tangentObstruction Γ m t).rescale s = tangentObstruction Γ m (s * t) := by
  simp only [tangentObstruction, TorusBundle.rescale_pi, TorusBundle.rescale_single,
    frameWeight_mul]

namespace NaturalRepresentation

variable {E E' : NaturalRepresentation Γ m}

variable (E) in
/-- The same spaces, on which the torus acts through the multiplication by `s`. -/
def rescale (s : ℂ) : NaturalRepresentation Γ m where
  __ := E
  action A := s • E.action A
  map_action I x := (map_smul (E.map I) s _).trans (congrArg (s • ·) (E.map_action I x))

theorem IsHom.rescale {f : ∀ A, E.space A →ₗ[ℂ] E'.space A} (hf : E.IsHom E' f) (s : ℂ) :
    (E.rescale s).IsHom (E'.rescale s) f where
  action A x := (map_smul (f A) s _).trans (congrArg (s • ·) (hf.action A x))
  map := hf.map
  tendsTo := hf.tendsTo

end NaturalRepresentation

theorem TorusBundle.HasFibres.rescale {E : NaturalRepresentation Γ m}
    {B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)} (hB : B.HasFibres E) (s : ℂ) :
    (B.rescale s).HasFibres (E.rescale s) := by
  obtain ⟨ε, h1, h2, h3⟩ := hB
  refine ⟨ε, fun A x => (map_smul (ε A) s _).trans ((congrArg (s • ·) (h1 A x)).trans ?_), h2, h3⟩
  exact funext fun i => (mul_smul s (B.weight i) (ε A x i)).symm

end GromovWitten.FixedMaps
