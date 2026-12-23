import Canon.Bordism.Higher.Comparison
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.EmbeddedCopies
import Canon.Lemmas.Bordism.Higher.EmbeddingUnique
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A vertex that contains a bordism of closed manifolds has no points beside it

A vertex of the bordisms cut along several directions may be a bordism `W` of closed manifolds
between two cuts of the last direction. Then in every other direction all its points lie strictly
after the first interval and before the last one. So it is the same to ask that `W` is the part of
the vertex in a box of cuts of all directions, with its ends over the cuts of the last direction.

## Main results

* `FurtherTheory.forall_strictlyBetween_of_isEmbeddedBordism`: there are no points beside `W`.
* `FurtherTheory.isEmbeddedBordism_iff`: boxes of cuts.
-/

open CategoryTheory Opposite Simplicial Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open HigherBord

/-- At an interior point where a coordinate of a map with injective differential is smallest or
largest, every tangent vector of a submanifold of the dimension of the source that contains the
image has that coordinate zero. -/
theorem apply_eq_zero_of_isExtrOn {n c : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {h : X → E} (hh : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ h) {w : X}
    (hw : (𝓡∂ (n + 1)).IsInteriorPoint w)
    (hinj : Injective (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) h w))
    {F : E → Fin c → ℝ} (hF : ContDiff ℝ ∞ F) (hFsurj : Surjective (fderiv ℝ F (h w)))
    (hdim : c + (n + 1) = Module.finrank ℝ E) {U : Set E} (hU : IsOpen U) (hwU : h w ∈ U)
    (hzero : ∀ x, h x ∈ U → F (h x) = 0) (g : E →L[ℝ] ℝ)
    (hg : IsExtrOn (fun x => g (h x)) univ w) {e : E} (he : fderiv ℝ F (h w) e = 0) :
    g e = 0 := by
  set y := extChartAt (𝓡∂ (n + 1)) w w
  set φ := h ∘ (extChartAt (𝓡∂ (n + 1)) w).symm
  have hrange : range (𝓡∂ (n + 1)) ∈ 𝓝 y := range_mem_nhds_isInteriorPoint hw
  have hmd : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, E) h w := (hh w).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ φ y := by
    have := ((mdifferentiableAt_iff _ _).1 hmd).2
    exact (this.congr (fun _ _ => rfl) rfl).differentiableAt hrange
  have hder : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) h w = fderiv ℝ φ y := by
    rw [hmd.mfderiv, fderivWithin_of_mem_nhds hrange]
    rfl
  have hyw : φ y = h w := congrArg h (extChartAt_to_inv (I := 𝓡∂ (n + 1)) w)
  have hφc : ContinuousAt φ y := hd.continuousAt
  -- the image of the differential is the tangent space
  have hFφ : fderiv ℝ (fun z => F (φ z)) y = 0 := by
    have hev : (fun z => F (φ z)) =ᶠ[𝓝 y] fun _ => (0 : Fin c → ℝ) := by
      filter_upwards [hφc.preimage_mem_nhds (hU.mem_nhds (hyw ▸ hwU))] with z hz
      exact hzero _ hz
    rw [hev.fderiv_eq]
    simp
  have hle : LinearMap.range (fderiv ℝ φ y : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] E) ≤
      LinearMap.ker (fderiv ℝ F (h w) : E →ₗ[ℝ] Fin c → ℝ) := by
    rintro _ ⟨v, rfl⟩
    have hcomp := fderiv_comp y ((hF.differentiable (by simp)).differentiableAt (x := φ y)) hd
    rw [show (F ∘ φ) = fun z => F (φ z) from rfl, hFφ, hyw] at hcomp
    exact (congrArg (fun L => L v) hcomp).symm
  have heq : LinearMap.range (fderiv ℝ φ y : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] E) =
      LinearMap.ker (fderiv ℝ F (h w) : E →ₗ[ℝ] Fin c → ℝ) := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [LinearMap.finrank_range_of_inj (by rw [← hder]; exact hinj)]
    have hsum := LinearMap.finrank_range_add_finrank_ker
      (fderiv ℝ F (h w) : E →ₗ[ℝ] Fin c → ℝ)
    rw [LinearMap.range_eq_top.2 hFsurj] at hsum
    simp only [finrank_top, Module.finrank_fin_fun, finrank_euclideanSpace_fin] at hsum ⊢
    omega
  obtain ⟨v, rfl⟩ := heq.ge he
  have hext : IsLocalExtr (fun z => g (φ z)) y := by
    have hval : g (φ y) = g (h w) := congrArg g hyw
    rcases hg with hg | hg
    · exact Or.inl (Eventually.of_forall fun z => hval.le.trans (hg (mem_univ _)))
    · exact Or.inr (Eventually.of_forall fun z =>
        (hg (mem_univ ((extChartAt (𝓡∂ (n + 1)) w).symm z))).trans hval.ge)
  have hgφ : fderiv ℝ (g ∘ φ) y = 0 := hext.fderiv_eq_zero
  rw [fderiv_comp y g.differentiableAt hd, g.fderiv] at hgφ
  exact congrArg (fun L => L v) hgφ

variable {k l : ℕ} {K : (Fin (1 + l) → SimplexCategory)ᵒᵖ}
  {q : (((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).obj K) _⦋0⦌} {u v : Fin (1 + l) → ℝ}

section Vertex

variable {r : ℕ} {σ : PBordSimplex r (1 + k) (1 + l) (fun i => (K.unop i).len) 0}
  {M N : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
  {J : W.carrier → TotalInf (1 + l) 0} {r' : ℕ}
  {J' : W.carrier → (Fin r' → ℝ) × (Fin (1 + l) → ℝ)}

/-- A point of the family between the cuts of every direction, and strictly between them in the
last, has in no other direction the coordinate of a cut: it is the image of an interior point of
the bordism, where that coordinate would be extreme, while the family is submersive there. -/
theorem not_eq_cut (hc : ∀ i, u i ∈ PBordGamma.cutInterval q i 0 ∧
      v i ∈ PBordGamma.cutInterval q i (Fin.last _)) (hI : σ.I = PBordGamma.intervals q)
    (hM : Total.toInf '' σ.M = PBordGamma.total q 0)
    (hs : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r' → ℝ) × (Fin (1 + l) → ℝ)) ∞ J')
    (hd : ∀ x, Injective (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r' → ℝ) × (Fin (1 + l) → ℝ)) J' x))
    (hJ : ∀ x, J x = Total.toInf ((J' x).1, (J' x).2, ExtSimplex.vertex 0))
    (hr : range J = PBordGamma.total q 0 ∩
      {y | ∀ i, u i ≤ y.2.1 i ∧ y.2.1 i ≤ v i})
    (hin : ∀ x, (J (W.inEnd x)).2.1 (Fin.addNat 0 l) =
      u (Fin.addNat 0 l))
    (hout : ∀ x, (J (W.outEnd x)).2.1 (Fin.addNat 0 l) =
      v (Fin.addNat 0 l))
    {z : Total r (1 + l) 0} (hz : z ∈ σ.M)
    (hbox : ∀ i, u i ≤ z.2.1 i ∧ z.2.1 i ≤ v i)
    (hl0 : u (Fin.addNat 0 l) < z.2.1 (Fin.addNat 0 l))
    (hl1 : z.2.1 (Fin.addNat 0 l) < v (Fin.addNat 0 l))
    (i : Fin (1 + l)) :
    z.2.1 i ≠ u i ∧ z.2.1 i ≠ v i := by
  obtain ⟨w, hw⟩ := hr.ge (show z.toInf ∈ _ ∩ _ from ⟨hM ▸ mem_image_of_mem _ hz, hbox⟩)
  -- the point is no point of an end
  have hwi : (𝓡∂ (k + 1)).IsInteriorPoint w := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    have hb' : w ∈ (𝓡∂ (k + 1)).boundary W.carrier := hb
    rw [W.boundary_eq] at hb'
    rcases hb' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · have hp' : p = (Manifold.halfLineMk 0, p.2) :=
        Prod.ext (EuclideanHalfSpace.ext _ _ (PiLp.ext fun a => by
          obtain rfl : a = (0 : Fin 1) := Subsingleton.elim _ _
          simpa [Manifold.halfLineMk] using hp)) rfl
      have := hin p.2
      rw [show W.inEnd p.2 = W.inCollar p by rw [hp']; rfl, hw] at this
      exact hl0.ne this.symm
    · have hp' : p = (Manifold.halfLineMk 0, p.2) :=
        Prod.ext (EuclideanHalfSpace.ext _ _ (PiLp.ext fun a => by
          obtain rfl : a = (0 : Fin 1) := Subsingleton.elim _ _
          simpa [Manifold.halfLineMk] using hp)) rfl
      have := hout p.2
      rw [show W.outEnd p.2 = W.outCollar p by rw [hp']; rfl, hw] at this
      exact hl1.ne this
  -- the map into the ambient space of the family
  let E := Ambient r (1 + l) 0
  let P : (Fin r' → ℝ) × (Fin (1 + l) → ℝ) →L[ℝ] E :=
    ((ContinuousLinearMap.fst ℝ _ _).comp (padProd r' r (1 + l))).prod
      ((ContinuousLinearMap.snd ℝ _ _).prod 0)
  let e₀ : E := (0, 0, (ExtSimplex.vertex 0 : ExtSimplex 0).1)
  let h : W.carrier → E := fun x => P (J' x) + e₀
  have hh : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, E) ∞ h :=
    ((P.contDiff.add contDiff_const).contMDiff).comp hs
  have hpre : ∀ x (p : Total r (1 + l) 0), p.toInf = J x →
      h x = p.toAmbient ∧ J' x = padProd r r' (1 + l) (p.1, p.2.1) := by
    intro x p hpx
    rw [hJ] at hpx
    have hp2 : p.2.2 = ExtSimplex.vertex 0 := ExtSimplex.eq_vertex_zero _
    have hp' : Total.toInf ((p.1, p.2.1, ExtSimplex.vertex 0) : Total r (1 + l) 0) =
        Total.toInf (((J' x).1, (J' x).2, ExtSimplex.vertex 0) : Total r' (1 + l) 0) := by
      rw [← hp2]
      exact hpx.trans (by rw [hp2])
    have hback : ((p.1, p.2.1) : (Fin r → ℝ) × (Fin (1 + l) → ℝ)) =
        padProd r' r (1 + l) (J' x) :=
      eq_padProd_of_toInf_eq (u := J' x) (u' := (p.1, p.2.1)) hp'
    refine ⟨?_, eq_padProd_of_toInf_eq (u := (p.1, p.2.1)) (u' := J' x) hp'.symm⟩
    have h2 : p.2.1 = (J' x).2 := congrArg (fun t : TotalInf (1 + l) 0 => t.2.1) hpx
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (padProd r' r (1 + l) (J' x)).1 + 0 = p.1
      rw [add_zero, ← hback]
    · show (J' x).2 + 0 = p.2.1
      rw [add_zero, h2]
    · show (0 : Fin (0 + 1) → ℝ) + (ExtSimplex.vertex 0 : ExtSimplex 0).1 = p.2.2.1
      exact (zero_add _).trans (congrArg Subtype.val hp2.symm)
  have hpt : ∀ x, ∃ p ∈ σ.M, h x = p.toAmbient ∧
      J' x = padProd r r' (1 + l) (p.1, p.2.1) := fun x => by
    obtain ⟨p, hp, hpx⟩ := hM.ge (hr.le (mem_range_self x)).1
    exact ⟨p, hp, hpre x p hpx⟩
  have hJz := hpre w z hw.symm
  have hinj : Injective (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, E) h w) := by
    let Q : E →L[ℝ] (Fin r' → ℝ) × (Fin (1 + l) → ℝ) :=
      (padProd r r' (1 + l)).comp ((ContinuousLinearMap.fst ℝ _ _).prod
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
    have hQ : Q ∘ h = J' := funext fun x => by
      obtain ⟨p, -, hp1, hp2⟩ := hpt x
      show Q (h x) = J' x
      rw [hp1, hp2]
      rfl
    have hcomp := mfderiv_comp w Q.mdifferentiableAt (hh.mdifferentiableAt (by simp) (x := w))
    rw [hQ] at hcomp
    intro a b hab
    refine hd w ?_
    rw [hcomp]
    exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin r' → ℝ) × (Fin (1 + l) → ℝ)) Q (h w)) hab
  have key : ∀ j : Fin ((K.unop i).len + 1),
      (σ.I i).a j z.2.2 ≤ z.2.1 i → z.2.1 i ≤ (σ.I i).b j z.2.2 →
      ¬ IsExtrOn (fun x => (J x).2.1 i) univ w := by
    intro j hj0 hj1 hext
    obtain ⟨-, c, F, hdim, ⟨hFs, hFsurj, U, hU, hzU, hMU⟩, -, hT⟩ :=
      σ.cut_submersive i j z hz hj0 hj1
    let g : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    obtain ⟨e, he, hpe⟩ := hT (fun a => if a.1 = i then (1 : ℝ) else 0, 0)
      ⟨trivial, Submodule.zero_mem _⟩
    have hge : g e = 1 := by
      have := congrFun (congrArg Prod.fst hpe) ⟨i, le_rfl⟩
      simp only [cutProj, LinearMap.coe_mk, AddHom.coe_mk, if_pos] at this
      exact this
    have hgh : (fun x => g (h x)) = fun x => (J x).2.1 i := funext fun x => by
      rw [hJ]
      show (J' x).2 i + (0 : ℝ) = (J' x).2 i
      exact add_zero _
    have := apply_eq_zero_of_isExtrOn hh hwi hinj hFs (hJz.1 ▸ hFsurj)
      (by show c + (k + 1) = Module.finrank ℝ (Ambient r (1 + l) 0); omega) hU
      (hJz.1 ▸ hzU) (fun x hx => by
        obtain ⟨p, hp, hp1, -⟩ := hpt x
        exact ((Set.ext_iff.1 hMU _).1 ⟨⟨p, hp, hp1.symm⟩, hx⟩).1)
      g (hgh ▸ hext) (e := e) (hJz.1 ▸ he)
    rw [hge] at this
    exact one_ne_zero this
  have hz2 := ExtSimplex.eq_vertex_zero z.2.2
  have hiz : (J w).2.1 i = z.2.1 i := by rw [hw]; rfl
  constructor <;> intro hcut
  · refine key 0 ?_ ?_ (Or.inl fun x _ => ?_)
    · rw [hI, hcut, hz2]; exact (hc i).1.1.1
    · rw [hI, hcut, hz2]; exact (hc i).1.1.2
    · show (J w).2.1 i ≤ (J x).2.1 i
      rw [hiz, hcut]
      exact ((hr.le (mem_range_self x)).2 i).1
  · refine key (Fin.last _) ?_ ?_ (Or.inr fun x _ => ?_)
    · rw [hI, hcut, hz2]; exact (hc i).2.1.1
    · rw [hI, hcut, hz2]; exact (hc i).2.1.2
    · show (J x).2.1 i ≤ (J w).2.1 i
      rw [hiz, hcut]
      exact ((hr.le (mem_range_self x)).2 i).2

/-- If a family lies strictly after the first interval and before the last one in the directions
before `i` and has a point over the closed interval `j` of the direction `i`, then it has points
with any given coordinates in the directions from `i` on, inside that interval and the box. -/
theorem exists_mem_of_mem_interval {i : Fin (1 + l)}
    (ih : ∀ i' < i, ∀ z ∈ σ.M, (σ.I i').b 0 (ExtSimplex.vertex 0) < z.2.1 i' ∧
      z.2.1 i' < (σ.I i').a (Fin.last _) (ExtSimplex.vertex 0))
    {j : Fin ((K.unop i).len + 1)} {x : Total r (1 + l) 0} (hx : x ∈ σ.M)
    (hxj : (σ.I i).a j (ExtSimplex.vertex 0) ≤ x.2.1 i ∧
      x.2.1 i ≤ (σ.I i).b j (ExtSimplex.vertex 0))
    {t : Fin (1 + l) → ℝ}
    (hti : t i ∈ Ioo ((σ.I i).a j (ExtSimplex.vertex 0)) ((σ.I i).b j (ExtSimplex.vertex 0)))
    (ht : ∀ a, a ≠ i → t a ∈ Ioo ((σ.I a).a 0 (ExtSimplex.vertex 0))
      ((σ.I a).b (Fin.last _) (ExtSimplex.vertex 0))) :
    ∃ y ∈ σ.M, ∀ a, i ≤ a → y.2.1 a = t a := by
  let g : ∀ a : Fin (1 + l), Fin ((if a = i then 0 else (K.unop a).len) + 1) →o
      Fin ((K.unop a).len + 1) := fun a =>
    if ha : a = i then OrderHom.const _ (ha ▸ j)
    else ⟨fun b => Fin.cast (by rw [if_neg ha]) b, fun _ _ h => h⟩
  have hgi : ∀ b, g i b = j := fun b => by simp [g]
  have hgne : ∀ a, a ≠ i → ∀ b, (g a b : ℕ) = b := fun a ha b => by
    simp only [g, dif_neg ha]
    rfl
  have hg0 : ∀ a, a ≠ i → g a 0 = 0 := fun a ha => Fin.ext (by simp [hgne a ha])
  have hgl : ∀ a, a ≠ i → g a (Fin.last _) = Fin.last _ := fun a ha =>
    Fin.ext (by simp [hgne a ha, if_neg ha])
  -- a point over the open interval
  obtain ⟨x₁, hx₁⟩ : ((σ.reindex g).M).Nonempty := by
    have hm := σ.image_upperCoords_mem_nhds i j hx (ExtSimplex.eq_vertex_zero x.2.2 ▸ hxj.1)
      (ExtSimplex.eq_vertex_zero x.2.2 ▸ hxj.2)
    let u : ℝ → ({a : Fin (1 + l) // i ≤ a} → ℝ) × ExtSimplex 0 := fun s =>
      (fun a => if a.1 = i then (1 - s) * x.2.1 i + s * t i else x.2.1 a.1, x.2.2)
    have hu : Continuous u := (continuous_pi fun a => by
      by_cases ha : a.1 = i
      · simp only [if_pos ha]; fun_prop
      · simp only [if_neg ha]; fun_prop).prodMk continuous_const
    have hu0 : u 0 = upperCoords i x.2 := Prod.ext (funext fun a => by
      by_cases ha : a.1 = i
      · simp [u, upperCoords, ha]
      · simp [u, upperCoords, if_neg ha]) rfl
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        u s ∈ (fun y : Total r (1 + l) 0 => upperCoords i y.2) '' σ.M ∧ s < 1 ∧ 0 < s := by
      refine (Eventually.filter_mono nhdsWithin_le_nhds ?_).and
        ((Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)).and
          self_mem_nhdsWithin)
      exact hu.continuousAt.preimage_mem_nhds (by rw [hu0]; exact hm)
    obtain ⟨s, ⟨y, hy, hys⟩, hs1, hs0⟩ := hev.exists
    refine ⟨y, hy, fun a => ?_⟩
    by_cases ha : a = i
    · subst ha
      have hyi : y.2.1 a = (1 - s) * x.2.1 a + s * t a := by
        simpa [u, upperCoords] using congrFun (congrArg Prod.fst hys) ⟨a, le_rfl⟩
      show (σ.I a).a (g a 0) y.2.2 < y.2.1 a ∧ y.2.1 a < (σ.I a).b (g a _) y.2.2
      rw [hgi, hgi, ExtSimplex.eq_vertex_zero y.2.2, hyi]
      constructor
      · nlinarith [hti.1, hxj.1, mul_pos hs0 (sub_pos.2 hti.1),
          mul_nonneg (sub_nonneg.2 hs1.le) (sub_nonneg.2 hxj.1)]
      · nlinarith [hti.2, hxj.2, mul_pos hs0 (sub_pos.2 hti.2),
          mul_nonneg (sub_nonneg.2 hs1.le) (sub_nonneg.2 hxj.2)]
    · show (σ.I a).a (g a 0) y.2.2 < y.2.1 a ∧ y.2.1 a < (σ.I a).b (g a _) y.2.2
      rw [hg0 a ha, hgl a ha]
      exact σ.subset_box y hy a
  rcases (σ.reindex g).eq_empty_or_image_upperCoords_eq i (fun y hy => ⟨0, (hy.2 i).1.le,
      le_of_lt (by
        have := (hy.2 i).2
        show y.2.1 i < (σ.I i).b (g i 0) y.2.2
        change y.2.1 i < (σ.I i).b (g i (Fin.last _)) y.2.2 at this
        rwa [hgi] at this ⊢)⟩)
      (fun y hy i' hi' => by
        show (σ.I i').b (g i' 0) y.2.2 ≤ y.2.1 i' ∧ y.2.1 i' ≤ (σ.I i').a (g i' _) y.2.2
        rw [hg0 i' hi'.ne, hgl i' hi'.ne, ExtSimplex.eq_vertex_zero y.2.2]
        exact ⟨(ih i' hi' y hy.1).1.le, (ih i' hi' y hy.1).2.le⟩)
    with h | h
  · rw [h] at hx₁
    exact hx₁.elim
  · have hbox : (t, ExtSimplex.vertex 0) ∈ boxFamily (σ.reindex g).I := fun a => by
      show (σ.I a).a (g a 0) _ < t a ∧ t a < (σ.I a).b (g a _) _
      by_cases ha : a = i
      · subst ha
        simpa [hgi] using hti
      · rw [hg0 a ha, hgl a ha]
        exact ht a ha
    obtain ⟨y, hy, hyq⟩ := h.superset ⟨_, hbox, rfl⟩
    exact ⟨y, hy.1, fun a ha => by
      simpa [upperCoords] using congrFun (congrArg Prod.fst hyq) ⟨a, ha⟩⟩

/-- If the part of the family between all cuts is a bordism with ends over the cuts of the last
direction, then in every earlier direction the family lies strictly after the first interval and
before the last one. -/
theorem forall_strictlyBetween_of_range
    (hu : ∀ i, u i ∈ Ioo ((PBordGamma.intervals q i).a 0 (ExtSimplex.vertex 0))
      ((PBordGamma.intervals q i).b 0 (ExtSimplex.vertex 0)))
    (hv : ∀ i, v i ∈ Ioo ((PBordGamma.intervals q i).a (Fin.last _) (ExtSimplex.vertex 0))
      ((PBordGamma.intervals q i).b (Fin.last _) (ExtSimplex.vertex 0)))
    (huv : ∀ i, u i < v i)
    (hI : σ.I = PBordGamma.intervals q)
    (hM : Total.toInf '' σ.M = PBordGamma.total q 0)
    (hs : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r' → ℝ) × (Fin (1 + l) → ℝ)) ∞ J')
    (hd : ∀ x, Injective (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r' → ℝ) × (Fin (1 + l) → ℝ)) J' x))
    (hJ : ∀ x, J x = Total.toInf ((J' x).1, (J' x).2, ExtSimplex.vertex 0))
    (hr : range J = PBordGamma.total q 0 ∩
      {y | ∀ i, u i ≤ y.2.1 i ∧ y.2.1 i ≤ v i})
    (hin : ∀ x, (J (W.inEnd x)).2.1 (Fin.addNat 0 l) =
      u (Fin.addNat 0 l))
    (hout : ∀ x, (J (W.outEnd x)).2.1 (Fin.addNat 0 l) =
      v (Fin.addNat 0 l)) :
    ∀ i : Fin (1 + l), i < Fin.addNat 0 l → ∀ z ∈ σ.M,
      (PBordGamma.intervals q i).b 0 (ExtSimplex.vertex 0) < z.2.1 i ∧
        z.2.1 i < (PBordGamma.intervals q i).a (Fin.last _) (ExtSimplex.vertex 0) := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
  intro hil z hz
  have ih' : ∀ i' < i, ∀ z ∈ σ.M, (σ.I i').b 0 (ExtSimplex.vertex 0) < z.2.1 i' ∧
      z.2.1 i' < (σ.I i').a (Fin.last _) (ExtSimplex.vertex 0) := fun i' hi' z hz =>
    hI ▸ ih i' hi' (hi'.trans hil) z hz
  -- nothing of the family is over a closed interval whose inner cut is a cut of the direction
  suffices key : ∀ (j : Fin ((K.unop i).len + 1)) (c : ℝ),
      c ∈ Ioo ((σ.I i).a j (ExtSimplex.vertex 0)) ((σ.I i).b j (ExtSimplex.vertex 0)) →
      (c = u i ∨ c = v i) →
      ∀ x ∈ σ.M, ¬((σ.I i).a j (ExtSimplex.vertex 0) ≤ x.2.1 i ∧
        x.2.1 i ≤ (σ.I i).b j (ExtSimplex.vertex 0)) by
    have hb := σ.subset_box z hz i
    rw [ExtSimplex.eq_vertex_zero z.2.2] at hb
    have h0 := key 0 _ (hI ▸ hu i) (Or.inl rfl) z hz
    have h1 := key (Fin.last _) _ (hI ▸ hv i) (Or.inr rfl) z hz
    rw [← hI]
    exact ⟨not_le.1 fun h => h0 ⟨hb.1.le, h⟩, not_le.1 fun h => h1 ⟨h, hb.2.le⟩⟩
  intro j c hc hcut x hx hxj
  let t₀ : Fin (1 + l) → ℝ := fun a => if a = i then c else (u a + v a) / 2
  obtain ⟨y, hy, hya⟩ := exists_mem_of_mem_interval ih' hx hxj (t := t₀)
    (by simpa [t₀] using hc) fun a ha => by
      rw [hI]
      simp only [t₀, if_neg ha]
      have h2 := hu a
      have h3 := hv a
      have h4 := huv a
      constructor <;> linarith [h2.1, h3.2]
  have hyl : y.2.1 (Fin.addNat 0 l) =
      (u (Fin.addNat 0 l) + v (Fin.addNat 0 l)) / 2 := by
    rw [hya _ hil.le]
    simp only [t₀, if_neg hil.ne']
  have hlu := huv (Fin.addNat 0 l)
  have hyi : y.2.1 i = c := by
    rw [hya i le_rfl]
    simp [t₀]
  have hyb : ∀ a, u a ≤ y.2.1 a ∧ y.2.1 a ≤ v a := by
    intro a
    rcases lt_or_ge a i with ha | ha
    · obtain ⟨h2, h3⟩ := ih a ha (ha.trans hil) y hy
      exact ⟨((hu a).2.trans h2).le, (h3.trans (hv a).1).le⟩
    · rw [hya a ha]
      simp only [t₀]
      have h4 := huv a
      split_ifs with h5
      · subst h5
        rcases hcut with hcut | hcut <;> rw [hcut] <;> constructor <;> linarith
      · constructor <;> linarith
  have hne := not_eq_cut (fun a => ⟨PBordGamma.mem_cutInterval_of_mem_Ioo (hu a),
      PBordGamma.mem_cutInterval_of_mem_Ioo (hv a)⟩)
    hI hM hs hd hJ hr hin hout hy hyb (by rw [hyl]; linarith)
    (by rw [hyl]; linarith) i
  rcases hcut with hcut | hcut
  · exact hne.1 (hyi.trans hcut)
  · exact hne.2 (hyi.trans hcut)

end Vertex

variable {M N : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
  {J : W.carrier → TotalInf (1 + l) 0}

/-- **Nothing beside an embedded bordism.**  If the slab of a vertex between two cuts of the last
direction is a bordism of closed manifolds, it is compact; so in every other direction all points of
the vertex lie strictly after the first interval and before the last one. -/
theorem forall_strictlyBetween_of_isEmbeddedBordism {c c' : ℝ}
    (h : PBordGamma.IsEmbeddedBordism q (Fin.addNat 0 l) c c' W J) :
    ∀ i : Fin (1 + l), i < Fin.addNat 0 l → ∀ z ∈ PBordGamma.total q 0,
      (PBordGamma.intervals q i).b 0 (ExtSimplex.vertex 0) < z.2.1 i ∧
        z.2.1 i < (PBordGamma.intervals q i).a (Fin.last _) (ExtSimplex.vertex 0) := by
  obtain ⟨⟨r, hσ⟩, -⟩ := q.2
  obtain ⟨σ, hI, hM⟩ := hσ 0
  obtain ⟨⟨hlt, j₀, j₁, -, hc, hc'⟩, r', J', hs, -, -, hJ, hr, -, -⟩ := h
  suffices key : ∀ i : Fin (1 + l), i < Fin.addNat 0 l → ∀ z ∈ σ.M,
      (σ.I i).b 0 (ExtSimplex.vertex 0) < z.2.1 i ∧
        z.2.1 i < (σ.I i).a (Fin.last _) (ExtSimplex.vertex 0) by
    rintro i hi _ hy
    obtain ⟨z, hz, rfl⟩ := hM.ge hy
    rw [← show σ.I i = PBordGamma.intervals q i from congrFun hI i]
    exact key i hi z hz
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
  intro hil z hz
  have hcont : Continuous fun w : W.carrier => (J' w).2 i :=
    (continuous_apply i).comp (continuous_snd.comp hs.continuous)
  have hbox : ∀ w, (J' w).2 i ∈ Ioo ((σ.I i).a 0 (ExtSimplex.vertex 0))
      ((σ.I i).b (Fin.last _) (ExtSimplex.vertex 0)) := fun w => by
    obtain ⟨y, hy, hyw⟩ := hM.ge (hr.le (mem_range_self w)).1
    have hb := σ.subset_box y hy i
    rw [ExtSimplex.eq_vertex_zero y.2.2] at hb
    have e : y.2.1 i = (J' w).2 i := congrArg (fun t : TotalInf (1 + l) 0 => t.2.1 i)
      (hyw.trans (hJ w))
    exact e ▸ hb
  -- a point over an interval of the direction gives points of the slab over all heights inside it
  have hfull : ∀ j : Fin ((K.unop i).len + 1),
      ((σ.I i).a j (ExtSimplex.vertex 0) ≤ z.2.1 i ∧ z.2.1 i ≤ (σ.I i).b j (ExtSimplex.vertex 0)) →
      ∀ t ∈ Ioo ((σ.I i).a j (ExtSimplex.vertex 0)) ((σ.I i).b j (ExtSimplex.vertex 0)),
        ∃ w, (J' w).2 i = t := by
    intro j hzj t ht
    let t₀ : Fin (1 + l) → ℝ := fun a => if a = i then t else if a = Fin.addNat 0 l then c else
      ((σ.I a).a 0 (ExtSimplex.vertex 0) + (σ.I a).b (Fin.last _) (ExtSimplex.vertex 0)) / 2
    obtain ⟨y, hy, hyt⟩ := exists_mem_of_mem_interval (fun i' hi' => ih i' hi' (hi'.trans hil)) hz
      hzj (t := t₀) (by simpa [t₀] using ht) fun a ha => by
        by_cases hal : a = Fin.addNat 0 l
        · subst hal
          simp only [t₀, if_neg ha, if_pos]
          exact hI ▸ hc.2
        · simp only [t₀, if_neg ha, if_neg hal]
          have h1 := (σ.I a).lt 0 (ExtSimplex.vertex 0)
          have h2 := (σ.I a).b_mono 0 _ (Fin.zero_le (Fin.last _)) (ExtSimplex.vertex 0)
          constructor <;> linarith
    have hyl : y.2.1 (Fin.addNat 0 l) = c := (hyt _ hil.le).trans (by simp [t₀, hil.ne'])
    obtain ⟨w, hw⟩ := hr.ge (show y.toInf ∈ _ ∩ _ from ⟨hM.le ⟨y, hy, rfl⟩,
      show c ≤ y.2.1 _ ∧ y.2.1 _ ≤ c' by rw [hyl]; exact ⟨le_rfl, hlt.le⟩⟩)
    refine ⟨w, ?_⟩
    have e : (J' w).2 i = y.2.1 i := congrArg (fun t : TotalInf (1 + l) 0 => t.2.1 i)
      ((hJ w).symm.trans hw)
    rw [e, hyt i le_rfl]
    simp [t₀]
  have hb := σ.subset_box z hz i
  rw [ExtSimplex.eq_vertex_zero z.2.2] at hb
  constructor
  · by_contra hn
    have hw := hfull 0 ⟨hb.1.le, not_lt.1 hn⟩
    have h0 := (σ.I i).lt 0 (ExtSimplex.vertex 0)
    obtain ⟨w₁, -⟩ := hw _ ⟨left_lt_add_div_two.2 h0, add_div_two_lt_right.2 h0⟩
    obtain ⟨w, -, hmin⟩ := isCompact_univ.exists_isMinOn ⟨w₁, mem_univ _⟩ hcont.continuousOn
    obtain ⟨t, ht0, ht1⟩ := exists_between (lt_min (hbox w).1 h0)
    obtain ⟨w', hw'⟩ := hw t ⟨ht0, ht1.trans_le (min_le_right _ _)⟩
    exact absurd (hmin (mem_univ w')) (not_le.2 (hw' ▸ ht1.trans_le (min_le_left _ _)))
  · by_contra hn
    have hw := hfull (Fin.last _) ⟨not_lt.1 hn, hb.2.le⟩
    have h0 := (σ.I i).lt (Fin.last _) (ExtSimplex.vertex 0)
    obtain ⟨w₁, -⟩ := hw _ ⟨left_lt_add_div_two.2 h0, add_div_two_lt_right.2 h0⟩
    obtain ⟨w, -, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨w₁, mem_univ _⟩ hcont.continuousOn
    obtain ⟨t, ht0, ht1⟩ := exists_between (max_lt (hbox w).2 h0)
    obtain ⟨w', hw'⟩ := hw t ⟨(le_max_right _ _).trans_lt ht0, ht1⟩
    exact absurd (hmax (mem_univ w')) (not_le.2 (hw' ▸ (le_max_left _ _).trans_lt ht0))

/-- Where a vertex has no points beside the cuts of the directions before the last, its part in the
box of the cuts is its part between the cuts of the last direction. -/
theorem total_inter_box (hu : ∀ i, u i ≤ (PBordGamma.intervals q i).b 0 (ExtSimplex.vertex 0))
    (hv : ∀ i, (PBordGamma.intervals q i).a (Fin.last _) (ExtSimplex.vertex 0) ≤ v i)
    (h : ∀ i : Fin (1 + l), i < Fin.addNat 0 l → ∀ z ∈ PBordGamma.total q 0,
      (PBordGamma.intervals q i).b 0 (ExtSimplex.vertex 0) < z.2.1 i ∧
        z.2.1 i < (PBordGamma.intervals q i).a (Fin.last _) (ExtSimplex.vertex 0)) :
    PBordGamma.total q 0 ∩ {y | ∀ i, u i ≤ y.2.1 i ∧ y.2.1 i ≤ v i} =
      PBordGamma.total q 0 ∩ {y | u (Fin.addNat 0 l) ≤ y.2.1 (Fin.addNat 0 l) ∧
        y.2.1 (Fin.addNat 0 l) ≤ v (Fin.addNat 0 l)} := by
  refine Subset.antisymm (fun y hy => ⟨hy.1, hy.2 _⟩) fun y hy => ⟨hy.1, fun i => ?_⟩
  by_cases hi : i = Fin.addNat 0 l
  · exact hi ▸ hy.2
  · obtain ⟨h0, h1⟩ := h i (lt_of_le_of_ne (by
      show (i : ℕ) ≤ _
      simp
      omega) hi) y hy.1
    exact ⟨(hu i).trans h0.le, h1.le.trans (hv i)⟩

/-- **Boxes of cuts.**  A bordism is embedded between two cuts of the last direction if and only if
it is embedded as the part of the vertex in a box of cuts of all directions, with the parts over the
cuts of the last direction as its ends. -/
theorem isEmbeddedBordism_iff
    (hu : ∀ i, u i ∈ Ioo ((PBordGamma.intervals q i).a 0 (ExtSimplex.vertex 0))
      ((PBordGamma.intervals q i).b 0 (ExtSimplex.vertex 0)))
    (hv : ∀ i, v i ∈ Ioo ((PBordGamma.intervals q i).a (Fin.last _) (ExtSimplex.vertex 0))
      ((PBordGamma.intervals q i).b (Fin.last _) (ExtSimplex.vertex 0)))
    (huv : ∀ i, u i < v i) :
    PBordGamma.IsEmbeddedBordism q (Fin.addNat 0 l) (u (Fin.addNat 0 l)) (v (Fin.addNat 0 l)) W J ↔
      ∃ (r' : ℕ) (J' : W.carrier → (Fin r' → ℝ) × (Fin (1 + l) → ℝ)),
        ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r' → ℝ) × (Fin (1 + l) → ℝ)) ∞ J' ∧ Injective J' ∧
        (∀ x, Injective
          (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r' → ℝ) × (Fin (1 + l) → ℝ)) J' x)) ∧
        (∀ x, J x = Total.toInf ((J' x).1, (J' x).2, ExtSimplex.vertex 0)) ∧
        range J = PBordGamma.total q 0 ∩ {y | ∀ i, u i ≤ y.2.1 i ∧ y.2.1 i ≤ v i} ∧
        range (J ∘ W.inEnd) = range J ∩ {y | y.2.1 (Fin.addNat 0 l) = u (Fin.addNat 0 l)} ∧
        range (J ∘ W.outEnd) = range J ∩ {y | y.2.1 (Fin.addNat 0 l) = v (Fin.addNat 0 l)} := by
  have hlu := (huv (Fin.addNat 0 l)).le
  have hfib : ∀ c ∈ Icc (u (Fin.addNat 0 l)) (v (Fin.addNat 0 l)),
      PBordGamma.total q 0 ∩ {y | u (Fin.addNat 0 l) ≤ y.2.1 (Fin.addNat 0 l) ∧
        y.2.1 (Fin.addNat 0 l) ≤ v (Fin.addNat 0 l)} ∩ {y | y.2.1 (Fin.addNat 0 l) = c} =
      PBordGamma.total q 0 ∩ {y | y.2.1 (Fin.addNat 0 l) = c} := fun c hc =>
    Subset.antisymm (fun y hy => ⟨hy.1.1, hy.2⟩) fun y hy => by
      have hyc : y.2.1 (Fin.addNat 0 l) = c := hy.2
      exact ⟨⟨hy.1, by rw [mem_ofPred_eq, hyc]; exact hc⟩, hyc⟩
  constructor
  · intro h
    have hbox := total_inter_box (fun i => (hu i).2.le) (fun i => (hv i).1.le)
      (forall_strictlyBetween_of_isEmbeddedBordism h)
    obtain ⟨-, r', J', hs, hi, hd, hJ, hr, h0, h1⟩ := h
    refine ⟨r', J', hs, hi, hd, hJ, hr.trans hbox.symm, ?_, ?_⟩
    · rw [h0, hr, hfib _ ⟨le_rfl, hlu⟩]
    · rw [h1, hr, hfib _ ⟨hlu, le_rfl⟩]
  · rintro ⟨r', J', hs, hi, hd, hJ, hr, h0, h1⟩
    obtain ⟨⟨r, hσ⟩, -⟩ := q.2
    obtain ⟨σ, hI, hM⟩ := hσ 0
    have hbox := total_inter_box (fun i => (hu i).2.le) (fun i => (hv i).1.le) fun i hil y hy => by
      obtain ⟨z, hz, rfl⟩ := hM.ge hy
      exact forall_strictlyBetween_of_range (σ := σ) hu hv huv hI hM hs hd hJ hr
        (fun x => (h0.le ⟨x, rfl⟩).2) (fun x => (h1.le ⟨x, rfl⟩).2) i hil z hz
    rw [hr, hbox] at h0 h1
    exact ⟨⟨huv _, 0, Fin.last _, Fin.zero_le _, PBordGamma.mem_cutInterval_of_mem_Ioo (hu _),
      PBordGamma.mem_cutInterval_of_mem_Ioo (hv _)⟩, r', J', hs, hi, hd, hJ, hr.trans hbox,
      h0.trans (hfib _ ⟨le_rfl, hlu⟩), h1.trans (hfib _ ⟨hlu, le_rfl⟩)⟩

end FurtherTheory
