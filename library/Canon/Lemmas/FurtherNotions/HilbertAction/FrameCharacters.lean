/-
The Euler characteristics of sheaves with a frame near a fixed point.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.LocalIsomorphisms
import Canon.Lemmas.FurtherNotions.HilbertAction.NearFrames
import Canon.Lemmas.FurtherNotions.HilbertAction.PointCharacters
import Canon.Lemmas.FurtherNotions.HilbertAction.SectionModules
import Canon.Lemmas.FurtherNotions.HilbertAction.Twists

/-!
# Sheaves with a frame near a fixed point

Near a fixed point a sheaf with a frame of homogeneous sections is a direct sum of twists of the
structure sheaf.

## Main results

* `Supplements.HilbertKTheory.FixedFlag.character_eq_mul`: its Euler characteristic.
-/

noncomputable section

open CategoryTheory Limits

namespace Supplements.GradedModule

open Degree

variable {Γ k R : Type} [AddCommGroup Γ] [DecidableEq Γ] [Field k] [CommRing R] [Algebra k R]
  {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜] {K : Type*} [Field K] {Q : Γ → K} {ε : R →ₐ[k] k}
  {T : Set R} {e : (Degree 𝒜 ⥤ ModuleCat.{0} k) → K} [IsNoetherianRing R]
  {V W : Degree 𝒜 ⥤ ModuleCat.{0} k}

/-- The Euler characteristics of two modules with a map that is bijective near the point. -/
theorem IsCharacter.eq_of_near (he : IsCharacter Q ε T e) (φ : V ⟶ W) (hV : IsKilled T V)
    (hW : IsKilled T W)
    (h : ∀ v (y : V.obj v), φ.app v y = 0 → ∃ f : v ⟶ v, ε (elt f) = 1 ∧ V.map f y = 0)
    (h' : ∀ v (y : W.obj v), ∃ (f : v ⟶ v) (x : V.obj v), ε (elt f) = 1 ∧
      W.map f y = φ.app v x) : e V = e W := by
  have h₁ : e (cokernel φ) = 0 := he.eq_zero (hW.of_epi (cokernel.π φ)) fun v y => by
    obtain ⟨y, rfl⟩ := surjective_app (cokernel.π φ) v y
    obtain ⟨f, x, hf, hx⟩ := h' v y
    refine ⟨f, hf, ?_⟩
    rw [← app_map, hx]
    exact congrArg (fun ψ : V ⟶ cokernel φ => ψ.app v x) (cokernel.condition φ)
  rw [← sub_eq_zero, he.isAdditiveOn.sub_eq φ hV hW, he.kernel_eq_zero φ hV h, h₁, sub_zero]

end Supplements.GradedModule

namespace Supplements.HilbertKTheory

open Functions Site GradedModule

variable {s : Finset ℕ} {E : Site s ⥤ ModuleCat.{0} ℂ} {n : ℕ} {w : Fin n → ℤ × ℤ}

namespace FixedFlag

variable (c : FixedFlag s)

/-- The value at the fixed point is that of the part of degree zero. -/
theorem eval_decompose (f : Functions c.frames) :
    c.eval (DirectSum.decompose (piece c.frames) f 0) = c.eval f := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose (piece c.frames) f]
  rw [map_sum, Finset.sum_eq_single 0 (fun v _ hv => c.eval_eq_zero hv (SetLike.coe_mem _))
    fun h => by rw [DFinsupp.notMem_support_iff.1 h, ZeroMemClass.coe_zero, map_zero]]

variable {c} {A : Site s} (hA : A.chart = c.frames) (hA₀ : A.weight = 0)

/-- The multiple of a section over the chart of a fixed point. -/
def times {v w : ℤ × ℤ} (a : piece c.frames (v + -w)) : A.up w ⟶ c.site v :=
  homOf hA.subset a.2 (show v - (A.weight + w) = v + -w by rw [hA₀, zero_add, sub_eq_add_neg])

theorem times_comp {v v' w : ℤ × ℤ} (a : piece c.frames (v + -w)) (b : piece c.frames (v' + -w))
    (f : c.site v ⟶ c.site v') (h : b = (a : Functions c.frames) * Hom.fn f) :
    times hA hA₀ a ≫ f = times hA hA₀ b :=
  hom_ext ((congrArg (· * Hom.fn f) (res_self _ a.1)).trans h.symm)

variable (hE : IsLinear E) (x : ∀ i, E.obj (A.up (w i)))

/-- The combinations of sections over the chart of a fixed point, in one degree. -/
def sumTimes (v : ℤ × ℤ) : (∀ i, piece c.frames (v + -w i)) →ₗ[ℂ] E.obj (c.site v) :=
  ∑ i, LinearMap.comp
    { toFun := fun a : piece c.frames (v + -w i) => E.map (times hA hA₀ a) (x i)
      map_add' := fun _ _ => hE.map_add rfl _
      map_smul' := fun _ _ => hE.map_smul rfl _ } (LinearMap.proj i)

theorem sumTimes_apply (v : ℤ × ℤ) (a : ∀ i, piece c.frames (v + -w i)) :
    sumTimes hA hA₀ hE x v a = ∑ i, E.map (times hA hA₀ (a i)) (x i) :=
  LinearMap.sum_apply _ _ _

/-- The combinations of sections over the chart of a fixed point. -/
def combination :
    c.degrees ⋙ piSheaf (fun i => shift (-w i) ⋙ structureSheaf s) ⟶ c.degrees ⋙ E where
  app v := ModuleCat.ofHom (sumTimes hA hA₀ hE x v.val)
  naturality v v' f := ModuleCat.hom_ext <| LinearMap.ext fun a => by
    refine (sumTimes_apply hA hA₀ hE x _ _).trans (Eq.trans ?_ ((congrArg (E.map (c.degrees.map f))
      (sumTimes_apply hA hA₀ hE x _ a)).trans (map_sum (E.map (c.degrees.map f)).hom _ _)).symm)
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (HilbertKTheory.map_map (times hA hA₀ (a i)) (c.degrees.map f) (x i)).symm
    exact congrArg (fun g => E.map g (x i)) (times_comp hA hA₀ (a i) _ (c.degrees.map f)
      (congrArg (· * _) (res_self (subset_refl c.frames) (a i).1))).symm

/-- The restriction to the chart `A` of the fixed point. -/
def back (v : ℤ × ℤ) : c.site v ⟶ A.up v :=
  restrict hA.symm.subset (show v = A.weight + v by rw [hA₀, zero_add])

/-- The restriction from the chart `A` of the fixed point. -/
def forth (v : ℤ × ℤ) : A.up v ⟶ c.site v :=
  restrict hA.subset (show A.weight + v = v by rw [hA₀, zero_add])

theorem of_sumTimes (hE : IsQuasiCoherent E) (v : ℤ × ℤ) (a : ∀ i, piece c.frames (v + -w i)) :
    Sections.of hE A v (E.map (back hA hA₀ v) (sumTimes hA hA₀ hE.isLinear x v a)) =
      ∑ i, res hA.symm.subset (a i).1 • Sections.of hE A (w i) (x i) := by
  rw [sumTimes_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_map]
  exact Sections.of_map (times hA hA₀ (a i) ≫ back hA hA₀ v) (mul_one _) (x i)

theorem mul_decompose_eq_zero {r a : Functions c.frames} {v : ℤ × ℤ} (ha : a ∈ piece c.frames v)
    (h : r * a = 0) : a * DirectSum.decompose (piece c.frames) r 0 = 0 := by
  rw [mul_comm, ← DirectSum.coe_decompose_mul_add_of_right_mem (piece c.frames) ha, h,
    DirectSum.decompose_zero]
  rfl

/-- The part of degree zero of a function, as a map of degrees. -/
def zeroHom (f : Functions c.frames) (v : Degree (piece c.frames)) : v ⟶ v :=
  Degree.hom (DirectSum.decompose (piece c.frames) f 0) (by
    rw [sub_self]
    exact SetLike.coe_mem _)

theorem elt_zeroHom (f : Functions c.frames) (v : Degree (piece c.frames)) :
    Degree.elt (zeroHom f v) = DirectSum.decompose (piece c.frames) f 0 := by
  rw [zeroHom, Degree.elt_hom]

theorem eval_zeroHom (f : Functions c.frames) (v : Degree (piece c.frames)) :
    c.eval (Degree.elt (zeroHom f v)) = c.eval f := by
  rw [elt_zeroHom, eval_decompose]

theorem map_zeroHom (hE : IsQuasiCoherent E) (r : Functions A.chart) (v : Degree (piece c.frames))
    (y : E.obj (c.site v.val)) : E.map (c.degrees.map (zeroHom (res hA.subset r) v)) y =
      E.map (forth hA hA₀ v.val)
        (Sections.proj v.val (r • Sections.of hE A v.val (E.map (back hA hA₀ v.val) y))) := by
  rw [Sections.proj_smul_of, map_map, map_map]
  refine map_congr ?_ y
  rw [fn_degrees_map, elt_zeroHom, comp_fn, comp_fn, component_fn, sub_self]
  exact (decompose_res hA.subset r 0).trans (((congrArg₂ (· * ·) (map_one _) (mul_one _)).trans
    (one_mul _)).symm)

/-- The combination over the chart of the fixed point with the same coefficients. -/
theorem map_forth_sum (hE : IsQuasiCoherent E) (g : Fin n → Functions A.chart) (v : ℤ × ℤ) :
    E.map (forth hA hA₀ v) (Sections.proj v (∑ i, g i • Sections.of hE A (w i) (x i))) =
      sumTimes hA hA₀ hE.isLinear x v fun i =>
        ⟨res hA.subset (DirectSum.decompose (piece A.chart) (g i) (v + -w i)),
          res_mem_piece hA.subset (SetLike.coe_mem _)⟩ := by
  rw [sumTimes_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Sections.proj_smul_of, map_map]
  refine map_congr ?_ _
  rw [comp_fn, component_fn, sub_eq_add_neg]
  exact mul_one _

variable {K : Type*} [Field K] {q t : K} {e : (Degree (piece c.frames) ⥤ ModuleCat.{0} ℂ) → K}
  {ε : Functions A.chart →ₐ[ℂ] ℂ} {x}

theorem character_piSheaf (he : IsCharacter (fun w : ℤ × ℤ => q ^ w.1 * t ^ w.2) c.eval ∅ e) :
    IsCoherent (piSheaf fun i => shift (-w i) ⋙ structureSheaf s) ∧
    e (c.degrees ⋙ piSheaf fun i => shift (-w i) ⋙ structureSheaf s) =
      (∑ i, q ^ (-w i).1 * t ^ (-w i).2) * e (c.degrees ⋙ structureSheaf s) := by
  have hO := isCoherent_structureSheaf s
  refine ((c.isAdditive he).isCoherent_piSheaf_and fun i => hO.shift (-w i)).imp_right fun h => ?_
  rw [h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ =>
    (c.isAdditive he).eq_smul hO (hO.shift (-w i)) (-w i) (Iso.refl _)

theorem exists_annihilator_near (hE : IsQuasiCoherent E)
    (hε : ∀ f, ε f = c.eval (res hA.subset f))
    (hx : IsFrameNear ε fun i => Sections.of hE A (w i) (x i)) : ∃ f : Functions c.frames,
      c.eval f = 1 ∧ ∀ v (a : ∀ i, piece c.frames (v + -w i)),
        sumTimes hA hA₀ hE.isLinear x v a = 0 → ∀ i, f * (a i : Functions c.frames) = 0 := by
  obtain ⟨r, hr, h⟩ := hx.exists_mul_eq_zero
  refine ⟨res hA.subset r, (hε r).symm.trans hr, fun v a ha i => ?_⟩
  have h₁ := h (fun i => res hA.symm.subset (a i).1) (by
    rw [← of_sumTimes hA hA₀ x hE, ha, map_zero, map_zero]) i
  have h₂ := congrArg (res hA.subset) h₁
  rwa [map_mul, map_zero, scale_scale, one_mul, res_self] at h₂

theorem exists_near (hE : IsQuasiCoherent E) (hε : ∀ f, ε f = c.eval (res hA.subset f))
    (hx : IsFrameNear ε fun i => Sections.of hE A (w i) (x i)) (v : Degree (piece c.frames))
    (y : E.obj (c.site v.val)) : ∃ (f : v ⟶ v) (a : ∀ i, piece c.frames (v.val + -w i)),
      c.eval (Degree.elt f) = 1 ∧
        E.map (c.degrees.map f) y = sumTimes hA hA₀ hE.isLinear x v.val a := by
  obtain ⟨r, g, hr, h, -⟩ := hx
  exact ⟨zeroHom (res hA.subset r) v, _, (eval_zeroHom _ v).trans ((hε r).symm.trans hr),
    (map_zeroHom hA hA₀ hE r v y).trans <| (congrArg (fun z => E.map (forth hA hA₀ v.val)
      (Sections.proj v.val z)) (h _)).trans (map_forth_sum hA hA₀ x hE _ v.val)⟩

theorem map_zeroHom_eq_zero {f : Functions c.frames} (v : Degree (piece c.frames))
    (a : ∀ i, piece c.frames (v.val + -w i)) (h : ∀ i, f * (a i : Functions c.frames) = 0) :
    (c.degrees ⋙ piSheaf fun i => shift (-w i) ⋙ structureSheaf s).map (zeroHom f v) a = 0 :=
  funext fun i => Subtype.ext <| (congrArg₂ (· * ·) (res_self (subset_refl c.frames) _)
    (elt_zeroHom f v)).trans (mul_decompose_eq_zero (a i).2 (h i))

include hA₀ in
/-- **The Euler characteristic of a sheaf with a frame near the fixed point.** -/
theorem character_eq_mul (he : IsCharacter (fun w : ℤ × ℤ => q ^ w.1 * t ^ w.2) c.eval ∅ e)
    (hε : ∀ f, ε f = c.eval (res hA.subset f)) (hE : IsCoherent E)
    (hx : IsFrameNear ε fun i => Sections.of hE.isQuasiCoherent A (w i) (x i)) :
    e (c.degrees ⋙ E) = (∑ i, q ^ (-w i).1 * t ^ (-w i).2) *
      e (c.degrees ⋙ structureSheaf s) := by
  obtain ⟨h₁, h₂⟩ := character_piSheaf (w := w) he
  obtain ⟨f, hf, h₃⟩ := exists_annihilator_near hA hA₀ hE.isQuasiCoherent hε hx
  rw [← h₂]
  refine (he.eq_of_near (combination hA hA₀ hE.isLinear x) (c.isKilled h₁) (c.isKilled hE)
    (fun v a ha => ⟨zeroHom f v, (eval_zeroHom f v).trans hf, map_zeroHom_eq_zero v a
      (h₃ v.val a ha)⟩) fun v y => ?_).symm
  obtain ⟨f, a, hf, h⟩ := exists_near hA hA₀ hE.isQuasiCoherent hε hx v y
  exact ⟨f, a, hf, h⟩

end FixedFlag

end Supplements.HilbertKTheory

end
