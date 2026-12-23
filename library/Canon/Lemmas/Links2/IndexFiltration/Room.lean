import Canon.Lemmas.Bordism.Higher.StrSimplex
import Canon.Lemmas.Links2.FramedFunction.Room
import Canon.Published2.BordismFamily.RegularCut

/-!
# Framed functions on bordisms in `ℝ^∞ × ℝ^d`

The bordisms of a tuple lie in some `ℝ^r × ℝ^d`, and so do the vectors of a framed function on them.
The last time is a framed function if it has no critical points.
-/

open CobordismProgram.LongManifold HigherBord Published2.BordismFamily
open scoped ContDiff Topology

namespace Published2.IndexFiltration

open FramedFunction

variable {r n d l m : ℕ} {k : ℤ}

/-- The tuple of a single bordism. -/
def single {K : Fin d → ℕ} (σ : PBordSimplex r n d K l) : StablePBordTuple n d 1 K l :=
  ⟨(σ.I, fun _ => Total.toInf '' σ.M), ⟨r, fun _ => ⟨σ, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The bordisms of a tuple, and their union, in some `ℝ^r × ℝ^d`. -/
theorem exists_simplices {K : Fin d → ℕ} (p : StablePBordTuple n d m K l) :
    ∃ (r : ℕ) (σ : Fin m → PBordSimplex r n d K l) (τ : PBordSimplex r n d K l),
      (∀ β, (σ β).I = p.1.1 ∧ Total.toInf '' (σ β).M = p.1.2 β ∧
        ∀ x ∈ (σ β).M, verticalSpace τ.M x = verticalSpace (σ β).M x) ∧
      τ.I = p.1.1 ∧ τ.M = ⋃ β, (σ β).M := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  choose σ hI hM using h
  have h1 : Pairwise (Function.onFun Disjoint fun β => (σ β).M) := fun β γ hβγ =>
    Disjoint.of_image (f := Total.toInf) (by rw [hM, hM]; exact hdisj hβγ)
  obtain ⟨τ, hτI, hτM⟩ := PBordSimplex.exists_iUnion p.1.1 σ hI h1
  refine ⟨r, σ, τ, fun β => ⟨hI β, hM β, fun x hx => ?_⟩, hτI, hτM⟩
  rw [hτM]
  exact PBordSimplex.verticalSpace_iUnion p.1.1 σ hI h1 β x hx

/-- The bordisms of a tuple form a single bordism in some `ℝ^r × ℝ^d`. -/
theorem exists_simplex {K : Fin d → ℕ} (p : StablePBordTuple n d m K l) :
    ∃ (r : ℕ) (σ : PBordSimplex r n d K l), σ.I = p.1.1 ∧ Total.toInf '' σ.M = ⋃ β, p.1.2 β := by
  obtain ⟨r, σ, τ, hσ, hI, hM⟩ := exists_simplices p
  refine ⟨r, τ, hI, ?_⟩
  rw [hM, Set.image_iUnion]
  exact Set.iUnion_congr fun β => (hσ β).2.1

/-- A framed function on a family in `ℝ^r × ℝ^d` gives one in `ℝ^∞ × ℝ^d`, extended by zero. -/
theorem exists_extension {M : Set (Total r d l)} {f : Total r d l → ℝ}
    {w : Total r d l → ℕ → (Fin r → ℝ) × (Fin d → ℝ)} (h : IsTypicalFamily n k M f w) :
    ∃ (F : TotalInf d l → ℝ) (V : TotalInf d l → ℕ → (ℕ → ℝ) × (Fin d → ℝ)),
      (∀ x ∈ M, F x.toInf = f x) ∧
      (∀ x ∈ M, ∀ i, V x.toInf i = (extendZero r (w x i).1, (w x i).2)) ∧
      Function.support F ⊆ Total.toInf '' M ∧ Function.support V ⊆ Total.toInf '' M ∧
      IsTypicalFamily n k M (F ∘ Total.toInf) w := by
  have ht (x : Total r d l) : ((fun i => x.toInf.1 i, x.toInf.2) : Total r d l) = x :=
    Prod.ext (funext fun i => by simp [Total.toInf, extendZero]) rfl
  have hx {β : Type} [Zero β] (g : TotalInf d l → β) {x : Total r d l} (hx : x ∈ M) :
      (Total.toInf '' M).indicator g x.toInf = g x.toInf :=
    Set.indicator_of_mem (Set.mem_image_of_mem _ hx) g
  refine ⟨(Total.toInf '' M).indicator fun x => f (fun i => x.1 i, x.2),
    (Total.toInf '' M).indicator fun x i => (extendZero r (w (fun i => x.1 i, x.2) i).1,
      (w (fun i => x.1 i, x.2) i).2), fun x hxM => by rw [hx _ hxM, ht], fun x hxM i => by
        rw [hx _ hxM, ht], Set.support_indicator_subset, Set.support_indicator_subset,
    h.congr (fun x hxM => ?_) fun _ _ => rfl⟩
  rw [Function.comp_apply, hx _ hxM, ht]

section LastTime

variable {M : Set (Total r (d + 1) l)} (hM : IsSubmersed n M)

include hM

/-- Where the tangent space has a vector in the last direction, the last time is not critical. -/
theorem fderiv_last_ne_zero {x : Total r (d + 1) l}
    {c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin (d + 1) → ℝ)}
    (hc : IsParametrization M x c) :
    fderiv ℝ (inMember (fun x => x.2.1 (Fin.last d)) x c) 0 ≠ 0 ↔
      ∃ v ∈ verticalSpace M x, v.2 (Fin.last d) ≠ 0 := by
  have h1 := (hc.contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h2 (u : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (inMember (fun x => x.2.1 (Fin.last d)) x c) 0 u =
        (fderiv ℝ c 0 u).2 (Fin.last d) :=
    DFunLike.congr_fun (((ContinuousLinearMap.proj (Fin.last d)).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin (d + 1) → ℝ))).hasFDerivAt.comp 0 h1).fderiv u
  constructor
  · intro h
    obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 h
    exact ⟨_, hc.fderiv_mem u, by rwa [← h2]⟩
  · rintro ⟨v, hv, h⟩ h0
    obtain ⟨u, rfl⟩ := hc.exists_fderiv_eq hM hv
    rw [← h2, h0] at h
    exact h rfl

/-- Where the last time has no critical points it is a framed function, and so are increasing
functions of it. -/
theorem isTypicalFamily_comp_last {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (h0 : ∀ t, 0 < deriv h t)
    (hv : ∀ x ∈ M, ∃ v ∈ verticalSpace M x, v.2 (Fin.last d) ≠ 0) :
    IsTypicalFamily n k M (fun x => h (x.2.1 (Fin.last d))) 0 := by
  refine ⟨hM, fun x _ => ⟨fun e => h (e.2.1 (Fin.last d)), by fun_prop, .of_forall fun _ => rfl⟩,
    fun x hx => ?_, fun _ => continuousOn_const⟩
  obtain ⟨c, hc⟩ := exists_isParametrization hM hx
  refine ⟨c, hc, 0, Fin.elim0, fun i => i.elim0, fun _ _ => rfl, .inl ⟨fun h1 => ?_, rfl⟩⟩
  refine (fderiv_last_ne_zero hM hc).2 (hv x hx) ?_
  have h2 : DifferentiableAt ℝ (inMember (fun x => x.2.1 (Fin.last d)) x c) 0 := by
    have := hc.contDiffAt.self_of_nhds.differentiableAt (by simp)
    unfold inMember
    fun_prop
  have h3 := ((hh.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt 0 h2.hasFDerivAt).fderiv
  exact (smul_eq_zero.1 (h3.symm.trans h1)).resolve_left (h0 _).ne'

/-- The last time without critical points is a framed function. -/
theorem isTypicalFamily_last (hv : ∀ x ∈ M, ∃ v ∈ verticalSpace M x, v.2 (Fin.last d) ≠ 0) :
    IsTypicalFamily n k M (fun x => x.2.1 (Fin.last d)) 0 :=
  isTypicalFamily_comp_last hM contDiff_id (fun t => by simp) hv

end LastTime

/-- With one interval in some direction the last time has no critical points. -/
theorem exists_last_ne_zero {K : Fin (d + 1) → ℕ} (σ : PBordSimplex r n (d + 1) K l)
    {i : Fin (d + 1)} (hi : K i = 0) {x : Total r (d + 1) l} (hx : x ∈ σ.M) :
    ((σ.I i).a 0 x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b 0 x.2.2) ∧
      ∃ v ∈ verticalSpace σ.M x, v.2 (Fin.last d) ≠ 0 := by
  have hbox := σ.subset_box x hx i
  rw [show Fin.last (K i) = 0 from Fin.ext hi] at hbox
  refine ⟨⟨hbox.1.le, hbox.2.le⟩, ?_⟩
  obtain ⟨hxM, c, F, -, hF, -, hsurj⟩ := σ.cut_submersive i 0 x hx hbox.1.le hbox.2.le
  obtain ⟨e, he, hp⟩ := hsurj (fun _ => 1, 0) ⟨trivial, Submodule.zero_mem _⟩
  refine ⟨(e.1, e.2.1), ?_, ?_⟩
  · have h : ((e.1, e.2.1, 0) : Ambient r (d + 1) l) = e :=
      Prod.ext rfl (Prod.ext rfl (congrArg Prod.snd hp).symm)
    change ((e.1, e.2.1, 0) : Ambient r (d + 1) l) ∈ tangentSpace _ _
    rw [h, tangentSpace_eq_ker hF hxM]
    exact he
  · exact (congrFun (congrArg Prod.fst hp) ⟨Fin.last d, Fin.le_last i⟩).trans_ne one_ne_zero

end Published2.IndexFiltration
