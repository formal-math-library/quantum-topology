/-
The morphisms between round curves are combinations of compositions of generators.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Faithful
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PictureInduction
import Canon.Lemmas.FurtherNotions.AnnularCobordism.SliceSpan

/-!
# Fullness

A surface of revolution of a picture without compact components is a composition of surfaces of
generators, and a dot on it slides to one of its ends.  So every morphism between round curves in
the Bar-Natan category of the annulus comes from the dotted Temperley–Lieb category.

## Main results

* `FurtherNotions.AnnularCobordism.surjective_of_genMor`
-/

open Set TopologicalSpace Function Manifold Jordan FoamCat
open scoped ContDiff Topology Real

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- The components of a smooth curve are path connected. -/
theorem joinedIn_of_mem_component {X : Set ℂ} (h : ∀ p ∈ X, PlaneCurve.IsCurveAt X p) {p q : ℂ}
    (hq : q ∈ connectedComponentIn X p) : JoinedIn X p q := by
  have hp : p ∈ X := connectedComponentIn_nonempty_iff.1 ⟨q, hq⟩
  have hloc : ∀ x ∈ X, ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ X ∩ V, JoinedIn X x y := by
    intro x hx
    obtain ⟨g, hg, t, ht⟩ := (h x hx).exists_arc hx
    obtain ⟨V, hV, hgV⟩ := isOpen_induced_iff.1 hg.isOpen_range
    refine ⟨V, hV, hgV.ge ⟨t, ht⟩, fun y hy => ?_⟩
    obtain ⟨s, hs⟩ := hgV.le (show (⟨y, hy.1⟩ : X) ∈ _ from hy.2)
    have h1 := (joinedIn_univ.2 (PathConnectedSpace.joined t s)).map_continuousOn
      (f := fun t => (g t : ℂ)) (continuous_subtype_val.comp hg.continuous).continuousOn
    rw [congrArg Subtype.val ht, congrArg Subtype.val hs] at h1
    exact h1.mono (by
      rintro _ ⟨u, -, rfl⟩
      exact (g u).2)
  choose! V hV hxV hVX using hloc
  by_contra hpq
  obtain ⟨y, hy, hy1, hy2⟩ := isPreconnected_connectedComponentIn (F := X) (x := p)
    (⋃ x ∈ {x ∈ X | JoinedIn X p x}, V x) (⋃ x ∈ {x ∈ X | ¬ JoinedIn X p x}, V x)
    (isOpen_biUnion fun x hx => hV x hx.1) (isOpen_biUnion fun x hx => hV x hx.1)
    (fun x hx => by
      have hxX := connectedComponentIn_subset _ _ hx
      by_cases hj : JoinedIn X p x
      · exact Or.inl (mem_biUnion ⟨hxX, hj⟩ (hxV x hxX))
      · exact Or.inr (mem_biUnion ⟨hxX, hj⟩ (hxV x hxX)))
    ⟨p, mem_connectedComponentIn hp, mem_biUnion ⟨hp, .refl hp⟩ (hxV p hp)⟩
    ⟨q, hq, mem_biUnion ⟨connectedComponentIn_subset _ _ hq, hpq⟩
      (hxV q (connectedComponentIn_subset _ _ hq))⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy1
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hy2
  have hyX := connectedComponentIn_subset _ _ hy
  exact hz.2 (hx.2.trans ((hVX x hx.1 y ⟨hyX, hyx⟩).trans (hVX z hz.1 y ⟨hyX, hyz⟩).symm))

/-- Turning a point of the closed half-plane by an angle does not change its radius and its level.
-/
theorem profile_ray (θ : ℝ) {p : ℂ} (hp : 0 ≤ p.re) : profile (ray θ p) = p :=
  Complex.ext (norm_ray θ hp) rfl

/-- Every point of space is its profile, turned by the angle of its first coordinate. -/
theorem ray_arg (q : ℂ × ℝ) : ray q.1.arg (profile q) = q :=
  Prod.ext (Complex.norm_mul_exp_arg_mul_I q.1) rfl

variable {n m : ℕ}

/-- Points over one component of a picture are joined on the surface of revolution. -/
theorem Picture.joinedIn_revolve (α : Picture n m) {p q : ℂ × ℝ}
    (h : profile q ∈ connectedComponentIn α.carrier (profile p)) :
    JoinedIn (revolve α.carrier) p q := by
  obtain ⟨a, b, ha, hab⟩ := α.exists_bound
  have hpα : profile p ∈ α.carrier := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
  have hray : ∀ θ, ∀ x ∈ α.carrier, ray θ x ∈ revolve α.carrier := fun θ x hx => by
    rwa [revolve, mem_preimage, profile_ray θ (ha.le.trans (hab x hx).1)]
  -- points on one circle
  have hturn : ∀ x : ℂ × ℝ, profile x ∈ α.carrier →
      JoinedIn (revolve α.carrier) x (ray 0 (profile x)) := fun x hx => by
    have h1 := (joinedIn_univ.2 (PathConnectedSpace.joined x.1.arg 0)).map_continuousOn
      (f := fun θ => ray θ (profile x)) (by
        unfold ray
        fun_prop)
    rw [ray_arg] at h1
    exact h1.mono (by
      rintro _ ⟨θ, -, rfl⟩
      exact hray θ _ hx)
  refine (hturn p hpα).trans (JoinedIn.trans ?_ (hturn q (connectedComponentIn_subset _ _ h)).symm)
  exact ((joinedIn_of_mem_component α.isCurveAt h).map_continuousOn
    (continuous_ray 0).continuousOn).mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact hray 0 x hx)

/-- A component of a picture that is not compact has an end. -/
theorem Picture.exists_end (α : Picture n m) {p : ℂ} (hp : p ∈ α.carrier)
    (h : ¬ IsCompact (connectedComponentIn α.carrier p)) :
    (∃ i < n, (⟨i + 1, 0⟩ : ℂ) ∈ connectedComponentIn α.carrier p) ∨
      ∃ i < m, (⟨i + 1, 1⟩ : ℂ) ∈ connectedComponentIn α.carrier p := by
  obtain ⟨q, hq, hq'⟩ := α.exists_mem_connectedComponentIn hp h
  obtain ⟨ε, hε, hcol⟩ := α.exists_collar
  have hqα := connectedComponentIn_subset _ _ hq
  rw [connectedComponentIn_eq hq]
  rcases hq' with h1 | h1
  · obtain ⟨i, hi, h2⟩ := ((hcol q).1 (by linarith)).1 hqα
    refine Or.inl ⟨i, hi, ?_⟩
    rw [← h2]
    exact mem_component_of_vertical (isPreconnected_Iic (a := 0)) (mem_Iic.2 h1)
      (fun t ht => ((hcol ⟨q.re, t⟩).1 ((mem_Iic.1 ht).trans_lt hε)).2 ⟨i, hi, h2⟩)
      (mem_Iic.2 le_rfl)
  · obtain ⟨i, hi, h2⟩ := ((hcol q).2 (by linarith)).1 hqα
    refine Or.inr ⟨i, hi, ?_⟩
    rw [← h2]
    exact mem_component_of_vertical (isPreconnected_Ici (a := 1)) (mem_Ici.2 h1)
      (fun t ht => ((hcol ⟨q.re, t⟩).2 (by
        show 1 - ε < t
        linarith [mem_Ici.1 ht])).2 ⟨i, hi, h2⟩) (mem_Ici.2 le_rfl)

section Generated

open Block DottedSurface

variable {k : Type*} [CommRing k]
  (S : ∀ n m : ℕ, Submodule k (Mor k (roundCurve n) (roundCurve m)))
  (hid : ∀ n, cls k (cylinder (roundCurve n)) ∈ S n n)
  (hcomp : ∀ {n m l : ℕ} {f : Mor k (roundCurve n) (roundCurve m)}
    {g : Mor k (roundCurve m) (roundCurve l)}, f ∈ S n m → g ∈ S m l → comp _ _ _ f g ∈ S n l)
  (hgen : ∀ {n m : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m), genMor k g a b hn hm ∈ S n m)

include hid hcomp hgen

/-- The surface of revolution of a picture without compact components is a composition of
generators. -/
theorem cls_surface_mem (α : Picture n m)
    (hα : ∀ p ∈ α.carrier, ¬ IsCompact (connectedComponentIn α.carrier p)) :
    cls k α.surface ∈ S n m := by
  refine Picture.IsInductive.induction (P := fun {n m} α => cls k α.surface ∈ S n m) ?_ α hα
  constructor
  · intro n m α β Θ hΘ h hβ
    rwa [Picture.cls_eq_of_isotopy hΘ h]
  · intro n m l α β γ c δ h0 h1 hδ hβ hβ' hγ hγ' hPβ hPγ
    rw [← Picture.comp_eq_of_cut h0 h1 hδ hβ hβ' hγ hγ']
    exact hcomp hPβ hPγ
  · intro n hn hm
    rw [show (picture (List.replicate n strand) 0 hn hm).surface = cylinder (roundCurve n) from
      DottedSurface.ext (ext fun q => ?_) rfl]
    · exact hid n
    · show ‖q.1‖ - 1 / 2 ∈ slice (List.replicate n strand) 0 q.2 ↔ q ∈ circles n ×ˢ univ
      rw [mem_slice_replicate_strand]
      simp only [circles, mem_prod, mem_univ, and_true, mem_ofPred_eq]
      exact exists_congr fun i => and_congr_right fun _ => by constructor <;> intro h <;> linarith
  · intro a b n m hn hm
    exact hgen .cup a b hn hm
  · intro a b n m hn hm
    exact hgen .cap a b hn hm

/-- The surface of revolution of a picture without compact components, with any dots, is a
composition of generators. -/
theorem cls_mem_of_carrier_eq {α : Picture n m}
    (hα : ∀ p ∈ α.carrier, ¬ IsCompact (connectedComponentIn α.carrier p))
    (V : DottedSurface (roundCurve n) (roundCurve m)) (hV : V.carrier = revolve α.carrier) :
    cls k V ∈ S n m := by
  induction hd : V.dots.ncard generalizing V with
  | zero =>
    rw [show V = α.surface from DottedSurface.ext hV ((ncard_eq_zero V.finite_dots).1 hd)]
    exact cls_surface_mem S hid hcomp hgen α hα
  | succ d ih =>
    obtain ⟨p, hp⟩ := nonempty_of_ncard_ne_zero (by omega : V.dots.ncard ≠ 0)
    let V' : DottedSurface (roundCurve n) (roundCurve m) :=
      { V with
        dots := V.dots \ {p}
        finite_dots := V.finite_dots.sdiff
        dots_subset := sdiff_subset.trans V.dots_subset }
    have hpV : p ∈ V'.carrier ∩ univ ×ˢ Ioo 0 1 := V.dots_subset hp
    have hp' : p ∉ V'.dots := fun h => h.2 rfl
    have hVV' : V'.addDot p hpV = V := DottedSurface.ext rfl (by
      show insert p (V.dots \ {p}) = V.dots
      rw [insert_sdiff_singleton, insert_eq_of_mem hp])
    have hV'S : cls k V' ∈ S n m := ih V' hV (by
      show (V.dots \ {p}).ncard = d
      rw [ncard_sdiff_singleton_of_mem hp, hd, Nat.add_sub_cancel])
    have hpα : profile p ∈ α.carrier := by
      have := hpV.1
      rwa [show V'.carrier = _ from hV] at this
    -- the dot comes from an end
    have hprof : ∀ (i : ℕ) (t : ℝ), profile (((i + 1 : ℝ) : ℂ), t) = ⟨i + 1, t⟩ := fun i t =>
      Complex.ext (by
        rw [profile_re, Complex.norm_real, Real.norm_of_nonneg (by positivity)]) rfl
    have hdot : ∀ {l i : ℕ} (hi : i < l), cls k (dottedCylinder (roundCurve l) ((i + 1 : ℝ) : ℂ)
        (mem_circles hi)) ∈ S l l := fun {l i} hi => by
      rw [← genSurface_dot i (l - (i + 1)) (by
        show i + 1 + (l - (i + 1)) = l
        omega) (by
        show i + 1 + (l - (i + 1)) = l
        omega) hi]
      exact hgen _ _ _ _ _
    have hjoin : ∀ (i : ℕ) (t : ℝ), (⟨i + 1, t⟩ : ℂ) ∈ connectedComponentIn α.carrier (profile p) →
        JoinedIn V'.carrier (((i + 1 : ℝ) : ℂ), t) p := fun i t h => by
      rw [show V'.carrier = revolve α.carrier from hV]
      refine (α.joinedIn_revolve ?_).symm
      rwa [hprof]
    rw [← hVV']
    rcases α.exists_end hpα (hα _ hpα) with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
    · rw [← comp_dottedCylinder_left V' (mem_circles hi) hpV hp' (hjoin i 0 h)]
      exact hcomp (hdot hi) hV'S
    · rw [← comp_dottedCylinder_right V' (mem_circles hi) hpV hp' (hjoin i 1 h)]
      exact hcomp hV'S (hdot hi)

end Generated

open CategoryTheory FoamCat.DottedTL DottedSurface in
/-- **Fullness.**  Over a field, every morphism between round curves comes from the dotted
Temperley–Lieb category. -/
theorem surjective_of_genMor {k : Type} [Field k]
    (F : ∀ n m : ℕ, (obj k n ⟶ obj k m) →ₗ[k] Mor k (roundCurve n) (roundCurve m))
    (hid : ∀ n, F n n (𝟙 _) = cls k (cylinder (roundCurve n)))
    (hcomp : ∀ {n m l : ℕ} (f : obj k n ⟶ obj k m) (g : obj k m ⟶ obj k l),
      F n l (f ≫ g) = comp _ _ _ (F n m f) (F m l g))
    (hgen : ∀ {n m : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
      (hm : a + g.cod + b = m), F n m (gen g a b hn hm) = genMor k g a b hn hm) (n m : ℕ) :
    Surjective (F n m) := by
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← span_revolve_eq_top, Submodule.span_le]
  rintro _ ⟨V, ⟨α, hα, hV⟩, rfl⟩
  refine cls_mem_of_carrier_eq (fun n m => LinearMap.range (F n m)) (fun n => ⟨_, hid n⟩) ?_
    (fun g a b hn hm => ⟨_, hgen g a b hn hm⟩) hα V hV
  rintro n m l _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
  exact ⟨f ≫ g, hcomp f g⟩

end FurtherNotions.AnnularCobordism
