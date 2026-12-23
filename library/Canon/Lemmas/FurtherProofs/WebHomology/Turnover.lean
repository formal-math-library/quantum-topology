/-
The two-sphere with three cone points of order two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Sphere
import Canon.Lemmas.FurtherProofs.WebHomology.VertexMap

/-!
# The link of a vertex

At a vertex of a web the orbifold is a cone over the quotient of the unit sphere by the even sign
changes of the coordinates.  This is a two-sphere with three cone points of order two.

## Main definition

* `FurtherProofs.WebHomology.Turnover`: the two-sphere with three cone points.
-/

open scoped Manifold ContDiff
open Set Metric Manifold
open InstantonWeb (IsFree signGroup signAct)

noncomputable section

namespace FurtherProofs.WebHomology

open TightWeb Orbifold

/-- Two signs change an even number of coordinates of space. -/
def evenFlip (g : ℤˣ × ℤˣ) : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.piLpCongrRight 2 fun k =>
    if ![g.2, g.1, g.1 * g.2] k = 1 then .refl ℝ ℝ else .neg ℝ

theorem evenFlip_apply (g : ℤˣ × ℤˣ) (x : Space) :
    evenFlip g x = signAct ![g.2, g.1, g.1 * g.2] x := by
  refine PiLp.ext fun k => ?_
  show (if ![g.2, g.1, g.1 * g.2] k = 1 then LinearIsometryEquiv.refl ℝ ℝ else .neg ℝ) (x k) =
    ((![g.2, g.1, g.1 * g.2] k : ℤˣ) : ℤ) * x k
  obtain h | h := Int.units_eq_one_or (![g.2, g.1, g.1 * g.2] k) <;> simp [h]

theorem evenFlip_one (x : Space) : evenFlip 1 x = x :=
  (evenFlip_apply 1 x).trans (PiLp.ext fun k => by fin_cases k <;> simp [signAct])

theorem evenFlip_mul (g k : ℤˣ × ℤˣ) (x : Space) :
    evenFlip (g * k) x = evenFlip g (evenFlip k x) := by
  rw [evenFlip_apply, evenFlip_apply, evenFlip_apply]
  refine PiLp.ext fun k => ?_
  fin_cases k <;> simp [signAct] <;> ring

/-- The even sign changes. -/
theorem mem_signGroup_iff {s : Fin 3 → ℤˣ} : s ∈ signGroup (Finset.univ : Finset (Fin 3)) ↔
    ∃ g : ℤˣ × ℤˣ, s = ![g.2, g.1, g.1 * g.2] := by
  refine ⟨fun h => ⟨(s 1, s 0), funext fun k => ?_⟩, ?_⟩
  · have h1 : s 0 * s 1 * s 2 = 1 := (Fin.prod_univ_three s).symm.trans h.2
    fin_cases k
    · rfl
    · rfl
    · show s 2 = s 1 * s 0
      rw [mul_comm (s 1), mul_eq_one_iff_eq_inv.1 h1, Int.units_inv_eq_self]
  · rintro ⟨g, rfl⟩
    refine ⟨fun k hk => absurd (Finset.mem_univ k) hk, ?_⟩
    rw [Fin.prod_univ_three]
    show g.2 * g.1 * (g.1 * g.2) = 1
    rw [mul_comm g.1, ← mul_assoc, mul_assoc g.2, mul_comm g.1, ← mul_assoc, Int.units_mul_self,
      one_mul, Int.units_mul_self]

/-- The fibres of the corner map are the orbits. -/
theorem vertexMap_eq_iff_exists_evenFlip {x y : Space} :
    vertexMap x = vertexMap y ↔ ∃ g, evenFlip g x = y := by
  simp only [vertexMap_eq_iff, mem_signGroup_iff, evenFlip_apply]
  exact ⟨fun ⟨_, ⟨g, hg⟩, h⟩ => ⟨g, hg ▸ h.symm⟩, fun ⟨g, h⟩ => ⟨_, ⟨g, rfl⟩, h.symm⟩⟩

/-- The tripod lies under the points which are fixed by a sign change. -/
theorem vertexMap_notMem_tripod_iff {x : Space} :
    vertexMap x ∉ tripod ↔ ∀ g, evenFlip g x = x → g = 1 := by
  have h (g : ℤˣ × ℤˣ) : ![g.2, g.1, g.1 * g.2] = 1 ↔ g = 1 :=
    ⟨fun h => Prod.ext (congrFun h 1) (congrFun h 0), by rintro rfl; decide⟩
  rw [vertexMap_mem_tripod_iff, not_not, IsFree]
  refine ⟨fun hx g hg => (h g).1 (hx _ (mem_signGroup_iff.2 ⟨g, rfl⟩) (evenFlip_apply g x ▸ hg)),
    fun hx s hs hsx => ?_⟩
  obtain ⟨g, rfl⟩ := mem_signGroup_iff.1 hs
  exact (h g).2 (hx g ((evenFlip_apply g x).trans hsx))

/-- The two-sphere with three cone points of order two. -/
def Turnover : Type := sphere (0 : Space) 1

namespace Turnover

instance : TopologicalSpace Turnover := inferInstanceAs (TopologicalSpace (sphere (0 : Space) 1))

instance : T2Space Turnover := inferInstanceAs (T2Space (sphere (0 : Space) 1))

instance : CompactSpace Turnover := inferInstanceAs (CompactSpace (sphere (0 : Space) 1))

/-- The point of the unit sphere. -/
def point (s : Turnover) : Space := s.1

theorem norm_point (s : Turnover) : ‖s.point‖ = 1 := norm_eq_of_mem_sphere (x := s)

theorem continuous_point : Continuous point := continuous_subtype_val

theorem injective_point : Function.Injective point := Subtype.val_injective

/-- The quotient map. -/
def map (y : sphere (0 : Space) 1) : Turnover := ⟨vertexMap y, by simp [norm_vertexMap]⟩

/-- Pairs of signs act on the unit sphere. -/
@[implicit_reducible]
def action : MulAction (ℤˣ × ℤˣ) (sphere (0 : Space) 1) where
  smul g := sphereEquiv (evenFlip g)
  one_smul y := Subtype.ext (evenFlip_one y)
  mul_smul g k y := Subtype.ext (evenFlip_mul g k y)

theorem isFiniteQuotient_map :
    letI := action
    IsFiniteQuotient (𝓡 2) (ℤˣ × ℤˣ) map := by
  let _ := action
  have := fact_finrank_euclideanSpace_succ 2
  have hn {y : Space} (h : ‖vertexMap y‖ = 1) : ‖y‖ = 1 := by
    rw [norm_vertexMap] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg y) two_ne_zero).1 h
  have hc : Continuous vertexMap := isProperMap_vertexMap.continuous
  refine ⟨fun g => (contMDiff_sphereEquiv (evenFlip g)).of_le (by simp),
    (hc.comp continuous_subtype_val).subtype_mk _, fun U hU => ?_, fun x => ?_,
    fun {y z} => Subtype.ext_iff.trans (vertexMap_eq_iff_exists_evenFlip.trans
      (exists_congr fun g => (Subtype.ext_iff (a1 := g • y) (a2 := z)).symm)),
    fun {_ _ g} c hg => ?_⟩
  · -- the image is a part of that of a cone
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
    have h1 : IsOpen ({0}ᶜ ∩ (fun x : Space => ‖x‖⁻¹ • x) ⁻¹' O) :=
      ContinuousOn.isOpen_inter_preimage ((continuousOn_id.norm.inv₀
        fun x hx => norm_ne_zero_iff.2 hx).smul continuousOn_id) isOpen_compl_singleton hO
    convert (isOpenMap_vertexMap _ h1).preimage continuous_point
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, ⟨ne_zero_of_mem_unit_sphere y, by simpa using hy⟩, rfl⟩
    · rintro ⟨y, ⟨-, hy⟩, h2⟩
      have h3 : ‖y‖ = 1 := hn (h2 ▸ norm_point x)
      refine ⟨⟨y, mem_sphere_zero_iff_norm.2 h3⟩, ?_, Subtype.ext h2⟩
      simpa [h3] using hy
  · obtain ⟨y, hy⟩ := surjective_vertexMap x.point
    exact ⟨⟨y, mem_sphere_zero_iff_norm.2 (hn (hy ▸ norm_point x))⟩, Subtype.ext hy⟩
  · let _ := sphereAction (⊤ : Subgroup (Space ≃ₗᵢ[ℝ] Space))
    refine (isFiniteQuotient_sphere (n := 2) (⊤ : Subgroup (Space ≃ₗᵢ[ℝ] Space))).null_fixed
      (g := ⟨evenFlip g, trivial⟩) c fun h => hg ?_
    have h1 : evenFlip g = .refl ℝ Space := congrArg Subtype.val h
    have h2 := (evenFlip_apply g !₂[1, 1, 1]).symm.trans (congrArg (· !₂[1, 1, 1]) h1)
    have h3 : ((g.2 : ℤ) : ℝ) * 1 = 1 := congrArg (· 0) h2
    have h4 : ((g.1 : ℤ) : ℝ) * 1 = 1 := congrArg (· 1) h2
    rw [mul_one] at h3 h4
    exact Prod.ext (Units.val_eq_one.1 (by exact_mod_cast h4))
      (Units.val_eq_one.1 (by exact_mod_cast h3))

instance : OrbifoldSpace (𝓡 2) Turnover :=
  letI := action
  isFiniteQuotient_map.orbifoldSpace

end Turnover

end FurtherProofs.WebHomology
