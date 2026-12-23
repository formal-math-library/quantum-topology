import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.AltSliceQuasicategory
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.PrLDuality.CylinderMaps

/-!
# Slices along inner fibrations

An inner fibration of quasicategories induces one of the slices under a diagram. A strongly
initial vertex with strongly initial image is initial over an inner fibration: two fillers of a
boundary starting at it are homotopic relative to the boundary below, and the homotopy lifts.

## Main results

* `InfinityCat.altSlice.innerFibration_postcomp`
* `InfinityCat.IsStronglyInitial.isInitialOver`
* `InfinityCat.isCoCartesianEdge_degenerate`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K C D E S : SSet.{u}}

/-- A degenerate edge is coCartesian for every inner fibration to a quasicategory. -/
theorem isCoCartesianEdge_degenerate {p : E ⟶ S} [InnerFibration p] [Quasicategory S] (x : E _⦋0⦌) :
    IsCoCartesianEdge p (E.σ 0 x) :=
  isCoCartesianEdge_of_invStruct p
    ⟨({ inv := Edge.id x
        homInvId := Edge.CompStruct.idCompId x
        invHomId := Edge.CompStruct.idCompId x } : (Edge.id x).InvStruct).ofEq rfl⟩

/-- The map of slices induced by an inner fibration is an inner fibration. -/
theorem altSlice.innerFibration_postcomp (g : C ⟶ D) [InnerFibration g] {p : K ⟶ C} {q : K ⟶ D}
    (hp : p ≫ g = q) : InnerFibration (altSlice.postcomp g hp) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  rename_i n
  refine ⟨fun {σ τ} sq₀ => ?_⟩
  obtain ⟨G, v, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq σ
  obtain ⟨T, t, hT₀, hT₁, rfl⟩ := altSlice.exists_lift_eq τ
  have hw := sq₀.w
  rw [altSlice.lift_postcomp, altSlice.comp_lift] at hw
  obtain ⟨hGT, hvt⟩ := altSlice.eq_of_lift_eq hw
  let S' : (K ⊗ Δ[n + 2]).Subcomplex := (⊥ : K.Subcomplex).unionProd Λ[n + 2, i]
  have hS : ∀ d (x : (K ⊗ Δ[n + 2]).obj d), x ∈ S'.obj d → x.2 ∈ (Λ[n + 2, i]).obj d :=
    fun d x hx ↦ ((Subcomplex.mem_unionProd_iff _ _ x).1 hx).resolve_right fun h ↦ h.elim
  let e : (S' : SSet.{u}) ⟶ K ⊗ (Λ[n + 2, i] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (S'.ι ≫ fst _ _) (Subcomplex.lift (S'.ι ≫ snd _ _) (by
      rintro d _ ⟨x, rfl⟩
      exact hS d _ x.2))
  have hinner : innerFibrations g := InnerFibration.mem
  have sqv : CommSq v (Λ[n + 2, i]).ι g t := ⟨hvt⟩
  have := (innerAnodyneExtensions.horn_ι h0 hn) g hinner
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds S' ((e ▷ Δ[1]) ≫ G) (fst _ _ ≫ p)
    (snd _ _ ≫ sqv.lift)
    (by rw [ι₀_comp_assoc, hG₀]; rfl)
    (by
      refine (ι₁_comp_assoc e G).trans ((congrArg (e ≫ ·) (hG₁.trans
        (congrArg (snd _ _ ≫ ·) sqv.fac_left.symm))).trans ?_)
      rfl)
  let U : ((K ⊗ Δ[n + 2]) ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    S'.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hU : innerAnodyneExtensions U.ι := innerAnodyneExtensions_unionProd_ι' S'
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) (innerAnodyneExtensions_unionProd_ι _ _
      (innerAnodyneExtensions.horn_ι h0 hn))
  have sqf : CommSq f U.ι g T := ⟨by
    ext d ⟨⟨z, c⟩, hy⟩
    by_cases hz : z ∈ S'.obj d
    · refine (congrArg (g.app d) (hfG d ⟨(z, c), hy⟩ hz)).trans ?_
      exact congrArg (fun φ => φ.app d ((z.1, ⟨z.2, hS d z hz⟩), c)) hGT
    · obtain ⟨j, rfl⟩ : ∃ j, c = endSimplex d j := exists_eq_endSimplex_of_mem_boundary
        (((Subcomplex.mem_unionProd_iff _ _ _).1 hy).resolve_right hz)
      obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
      · refine (congrArg (g.app d) (hf₀ d ⟨(z, endSimplex d 0), hy⟩ rfl)).trans ?_
        exact (congrArg (fun φ : K ⟶ D => φ.app d z.1) hp).trans
          (congrArg (fun φ => φ.app d z) hT₀).symm
      · refine (congrArg (g.app d) (hf₁ d ⟨(z, endSimplex d 1), hy⟩ rfl)).trans ?_
        exact (congrArg (fun φ : Δ[n + 2] ⟶ D => φ.app d z.2) sqv.fac_right).trans
          (congrArg (fun φ => φ.app d z) hT₁).symm⟩
  have := hU g hinner
  have hF' : ∀ d x (hx : x ∈ U.obj d), sqf.lift.app d x = f.app d ⟨x, hx⟩ :=
    fun d x hx ↦ congrArg (fun φ ↦ φ.app d ⟨x, hx⟩) sqf.fac_left
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (z : (K ⊗ Δ[n + 2]).obj d) (j : Fin 2),
      (z, endSimplex d j) ∈ U.obj d := fun d z j ↦ (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  refine ⟨⟨{ l := altSlice.lift sqf.lift sqv.lift ?_ ?_, fac_left := ?_, fac_right := ?_ }⟩⟩
  · ext d z
    exact (hF' d _ (hends d z 0)).trans (hf₀ d _ rfl)
  · ext d z
    exact (hF' d _ (hends d z 1)).trans (hf₁ d _ rfl)
  · rw [altSlice.comp_lift]
    congr 1
    · ext d ⟨⟨k, z⟩, c⟩
      have hk : (k, z.1) ∈ S'.obj d := (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl z.2)
      exact (hF' d ((k, z.1), c) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hk))).trans
        (hfG d _ hk)
    · exact sqv.fac_left
  · rw [altSlice.lift_postcomp]
    congr 1
    · exact sqf.fac_right
    · exact sqv.fac_right

/-- A strongly initial vertex with strongly initial image is initial over an inner fibration of
quasicategories. -/
theorem IsStronglyInitial.isInitialOver {p : E ⟶ S} [InnerFibration p] [Quasicategory S]
    {z : E _⦋0⦌} (hz : IsStronglyInitial z) (hpz : IsStronglyInitial (p.app _ z)) :
    IsInitialOver p z := by
  intro n σ τ hστ hv
  obtain ⟨l, hl⟩ := hz n σ hv
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  obtain ⟨w, hw₀, hw₁, hwA⟩ := exists_glueEnds A (fst _ _ ≫ σ ≫ p) (l ≫ p) τ
    (by rw [ι₀_fst_assoc, ← hl, Category.assoc]) (by rw [ι₁_fst_assoc, hστ])
  let U : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hA : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    change b ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌)
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ b
  have hU : ∀ b : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌, b ∈ U.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (hA _))
  have hfirst : ∀ (m : ℕ) (b : (Δ[n + 1] : SSet.{u}) _⦋m⦌), b ∉ A.obj (op ⦋m⦌) →
      (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op b =
        (boundaryVertex n 0).1 := fun m b hb => by
    have hs : Function.Surjective (stdSimplex.asOrderHom b) := by
      by_contra h
      exact hb h
    obtain ⟨j, hj⟩ := hs 0
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    exact le_antisymm (((stdSimplex.asOrderHom b).monotone (Fin.zero_le j)).trans hj.le)
      (Fin.zero_le _)
  have hσz : ∀ (x : (A : SSet.{u}) _⦋0⦌), x.1 = (boundaryVertex n 0).1 → σ.app _ x = z :=
    fun x hx => (congrArg (σ.app (op ⦋0⦌)) (Subtype.ext hx : x = boundaryVertex n 0)).trans hv
  obtain ⟨H, hH⟩ := hpz.exists_extension U hU w fun m b hb hbU => by
    have hb₁ : b.1 ∉ A.obj (op ⦋m + 1⦌) := fun h =>
      hbU ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
    refine (hwA _ _ (hA _)).trans ?_
    exact congrArg (p.app (op ⦋0⦌)) (hσz ⟨_, hA _⟩ (hfirst _ _ hb₁))
  have hH' : ∀ d x (hx : x ∈ U.obj d), H.app d x = w.app d ⟨x, hx⟩ :=
    fun d x hx => congrArg (fun φ => φ.app d ⟨x, hx⟩) hH
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (x : (Δ[n + 1] : SSet.{u}).obj d) (j : Fin 2),
      (x, endSimplex d j) ∈ U.obj d := fun d x j => (Subcomplex.mem_unionProd_iff _ _ _).2
    (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  obtain ⟨L, hL, hL₀, hLp⟩ := exists_lift_homotopy_zero (p := p) A hA (snd _ _ ≫ σ) l
    ((β_ _ _).hom ≫ H) (by rw [lift_snd_assoc, Category.id_comp]; exact hl.symm)
    (by
      ext d ⟨t, x, hx⟩
      exact ((hH' d (x, t) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx))).trans
        (hwA d _ hx)).symm)
    (by
      ext d x
      exact ((hH' d (x, endSimplex d 0) (hends d x 0)).trans (hw₀ d _ rfl)).symm)
    fun m b hb hbA => by
      rw [lift_snd_assoc]
      erw [const_comp]
      erw [hσz _ (hfirst _ _ hbA)]
      have e : SSet.yonedaEquiv (SSet.const z : Δ[1] ⟶ E) = E.σ 0 z :=
        congrArg (fun θ => E.map (Quiver.Hom.op θ) z)
          (Subsingleton.elim ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0) (SimplexCategory.σ 0))
      rw [e]
      exact isCoCartesianEdge_degenerate z
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ L, ?_, ?_⟩
  · ext d x
    exact congrArg (fun φ => φ.app d (endSimplex d 1, x)) hL
  · rw [Category.assoc, hLp]
    ext d x
    exact (hH' d (x, endSimplex d 1) (hends d x 1)).trans (hw₁ d _ rfl)

end InfinityCat
