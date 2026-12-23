import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.QuadFaces
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SquareCoherent
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.RegularTransfer

/-!
# The exchange matrix after a diagonal exchange

The exchange matrix of the `m`-triangulation after a diagonal exchange without self-folded faces
is the one before, mutated along the flip of the square, in the names given by the places of the
vertices.

* `GarsideBaxter.DonaldsonThomas.SideFlip.flipRun`: the mutations, at inner vertices.
* `GarsideBaxter.DonaldsonThomas.SideFlip.isSeedRun_flip`: the matrix on all vertices.
* `GarsideBaxter.DonaldsonThomas.SideFlip.xMutationRun_flipRun`: regularity and the coordinates of
  the square.
-/

open Cluster Cluster.FlipSeed

namespace GarsideBaxter.DonaldsonThomas

variable {m : ℕ} {F F' E E' : Type*}

/-- The centres of a flip are inside the square. -/
theorem isInner_of_mem_quadMutations (hm : 2 ≤ m) {u : QuadPoint m} (hu : u ∈ quadMutations m) :
    IsInner (m : ℤ) u.1 := by
  rw [quadMutations_eq hm] at hu
  have key : ∀ n ≤ m - 1, u ∈ quadSteps hm n → IsInner (m : ℤ) u.1 := by
    intro n hn
    induction n with
    | zero => simp [quadSteps]
    | succ n ih =>
      rw [quadSteps_succ, List.mem_append]
      rintro (h | h)
      · exact ih (by omega) h
      · have h' := (mem_quadStep hm hn).1 h
        simp only [InStep, IsInner] at h' ⊢
        omega
  exact key _ le_rfl hu

namespace SideFlip

variable {side : F → Fin 3 → E} {f₁ : F} {k₁ : Fin 3} {f₂ : F} {k₂ : Fin 3}
  (hm : 2 ≤ m) (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) (hle : Surface.SideLeTwo side)

/-- The mutations of the flip of a square, at inner vertices of the surface. -/
noncomputable def flipRun : List (InnerVertex side m) :=
  (quadMutations m).pmap
    (fun u hu => ⟨squareMap side f₁ k₁ f₂ k₂ hm u, isInner_squareMap hm hd hf hle hu⟩)
    fun _ hu => isInner_of_mem_quadMutations hm hu

/-- The vertices of the mutations. -/
theorem flipRun_map_val : (flipRun hm hf hd hle).map (fun v : InnerVertex side m => v.1) =
    (quadMutations m).map (squareMap side f₁ k₁ f₂ k₂ hm) := by
  unfold flipRun
  exact (List.map_pmap ..).trans (List.pmap_eq_map _)

variable [Fintype F] [DecidableEq F]

open Classical in
/-- **The matrix on all vertices after the exchange.** -/
theorem vertexExchange_flipSide_eq_foldl (hT₁ : Function.Injective (side f₁))
    (hT₂ : Function.Injective (side f₂)) (hne₁ : side f₁ (k₁ + 2) ≠ side f₂ (k₂ + 1))
    (hne₂ : side f₂ (k₂ + 2) ≠ side f₁ (k₁ + 1)) (a b : Quot (VertexGlued side m)) :
    vertexExchange (Surface.flipSide side f₁ k₁ f₂ k₂) m ((vertexEquiv hf hd hle).symm a)
        ((vertexEquiv hf hd hle).symm b) =
      ((quadMutations m).map (squareMap side f₁ k₁ f₂ k₂ hm)).foldl (matrixMutation id)
        (vertexExchange side m) a b := by
  have h := isAmalgam_square hm hd hf hle (F := F)
  rw [← quadMatrix_eq_amalgamate hm] at h
  have h' := (h.foldl (fun u hu => isInner_of_mem_quadMutations hm hu)
    (isCoherentRun_square hm hf hd hle hT₁ hT₂ hne₁ hne₂)).eq_add a b
  rw [vertexExchange_flipSide hm hd hf hle a b, h', foldl_quadMutations hm]

open Classical in
/-- **The exchange matrix after a diagonal exchange** is that of the run of the flip, on all
vertices. -/
theorem isSeedRun_flip (hT₁ : Function.Injective (side f₁)) (hT₂ : Function.Injective (side f₂))
    (hne₁ : side f₁ (k₁ + 2) ≠ side f₂ (k₂ + 1)) (hne₂ : side f₂ (k₂ + 2) ≠ side f₁ (k₁ + 1))
    {C : Quot (VertexGlued (Surface.flipSide side f₁ k₁ f₂ k₂) m) ≃ Quot (VertexGlued side m) →
      Prop} (hC : C (vertexEquiv hf hd hle)) :
    IsSeedRunWith side (Surface.flipSide side f₁ k₁ f₂ k₂) m C (flipRun hm hf hd hle)
      (innerVertexEquiv hf hd hle) := by
  refine ⟨vertexEquiv hf hd hle, hC, fun _ => rfl, fun a b _ => ?_⟩
  rw [flipRun_map_val hm hf hd hle,
    ← vertexExchange_flipSide_eq_foldl hm hf hd hle hT₁ hT₂ hne₁ hne₂, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

open Classical in
/-- **The coordinates of a flip.**  If the coordinates are products over the square, up to a
factor that is `1` inside it, and the run of the flip is regular, then the run of the square is
regular and the new coordinates are the products of its values. -/
theorem xMutationRun_flipRun {S : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S F E) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    (hT₁ : Function.Injective (T.side f₁)) (hT₂ : Function.Injective (T.side f₂))
    (hne₁ : T.side f₁ (k₁ + 2) ≠ T.side f₂ (k₂ + 1))
    (hne₂ : T.side f₂ (k₂ + 2) ≠ T.side f₁ (k₁ + 1)) {K : Type*} [Field K]
    {x r : Quot (VertexGlued T.side m) → K} {y : QuadPoint m → K}
    (hr : ∀ u : QuadPoint m, IsInner (m : ℤ) u.1 → r (squareMap T.side f₁ k₁ f₂ k₂ hm u) = 1)
    (hx : ∀ a, x a = r a * ∏ i with squareMap T.side f₁ k₁ f₂ k₂ hm i = a, y i)
    (hreg : IsRegularRun (mTriangulationExchange T m) (flipRun hm hf hd T.sideLeTwo)
      fun v : InnerVertex T.side m => x v.1) :
    IsRegularRun (quadMatrix m) (quadMutations m) y ∧
      ∀ v : InnerVertex T.side m,
        xMutationRun (mTriangulationExchange T m) (flipRun hm hf hd T.sideLeTwo)
            (fun v : InnerVertex T.side m => x v.1) v =
          r v.1 * ∏ i with squareMap T.side f₁ k₁ f₂ k₂ hm i = v.1,
            xMutationRun (quadMatrix m) (quadMutations m) y i := by
  have hA := isAmalgam_square hm hd hf T.sideLeTwo (F := F)
  rw [← quadMatrix_eq_amalgamate hm] at hA
  have hU : ∀ u ∈ quadMutations m, IsInner (m : ℤ) u.1 := fun u hu =>
    isInner_of_mem_quadMutations hm hu
  have hco := isCoherentRun_square hm hf hd T.sideLeTwo hT₁ hT₂ hne₁ hne₂
  have hinj : Function.Injective fun v : InnerVertex T.side m => v.1 :=
    fun v w h => Subtype.ext h
  have hsub : ∀ v w : InnerVertex T.side m, vertexExchange T.side m v.1 w.1 =
      mTriangulationExchange T m v w := fun v w =>
    (congrFun (congrFun (mTriangulationExchange_eq_submatrix T) v) w).symm
  refine ⟨hA.isRegularRun hr hU hco hx ?_, fun v => ?_⟩
  · rw [← flipRun_map_val hm hf hd T.sideLeTwo]
    exact (isRegularRun_injective hinj _ hsub x).2 hreg
  · rw [← xMutationRun_injective hinj _ hsub x v, flipRun_map_val hm hf hd T.sideLeTwo]
    exact hA.xMutationRun_eq hr hU hco hx v.1

open Classical in
/-- **The coordinates of a flip, as changes.**  When the coordinates at the points inside the
square are the values `y` of the square, a regular run of the flip multiplies every coordinate
by the changes of `y` at the points of the square that it is. -/
theorem xMutationRun_flipRun_eq_mul {S : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S F E) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    (hT₁ : Function.Injective (T.side f₁)) (hT₂ : Function.Injective (T.side f₂))
    (hne₁ : T.side f₁ (k₁ + 2) ≠ T.side f₂ (k₂ + 1))
    (hne₂ : T.side f₂ (k₂ + 2) ≠ T.side f₁ (k₁ + 1)) {K : Type*} [Field K]
    {x : Quot (VertexGlued T.side m) → K} {y : QuadPoint m → K} (hy : ∀ i, y i ≠ 0)
    (hxy : ∀ u : QuadPoint m, IsInner (m : ℤ) u.1 →
      x (squareMap T.side f₁ k₁ f₂ k₂ hm u) = y u)
    (hreg : IsRegularRun (mTriangulationExchange T m) (flipRun hm hf hd T.sideLeTwo)
      fun v : InnerVertex T.side m => x v.1) :
    IsRegularRun (quadMatrix m) (quadMutations m) y ∧
      ∀ v : InnerVertex T.side m,
        xMutationRun (mTriangulationExchange T m) (flipRun hm hf hd T.sideLeTwo)
            (fun v : InnerVertex T.side m => x v.1) v =
          x v.1 * ∏ i with squareMap T.side f₁ k₁ f₂ k₂ hm i = v.1,
            xMutationRun (quadMatrix m) (quadMutations m) y i / y i := by
  set g := squareMap T.side f₁ k₁ f₂ k₂ hm
  have hfib : ∀ a, ∏ i with g i = a, y i ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.2 fun i _ => hy i
  have hr : ∀ u : QuadPoint m, IsInner (m : ℤ) u.1 →
      x (g u) / ∏ i with g i = g u, y i = 1 := fun u hu => by
    have hs : ({i | g i = g u} : Finset (QuadPoint m)) = {u} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨eq_of_squareMap_eq hm hd hf T.sideLeTwo hu, fun e => e ▸ rfl⟩
    rw [hs, Finset.prod_singleton, hxy u hu, div_self (hy u)]
  obtain ⟨h₁, h₂⟩ := xMutationRun_flipRun hm hf T hd hT₁ hT₂ hne₁ hne₂
    (r := fun a => x a / ∏ i with g i = a, y i) hr
    (fun a => (div_mul_cancel₀ _ (hfib a)).symm) hreg
  refine ⟨h₁, fun v => (h₂ v).trans ?_⟩
  rw [Finset.prod_div_distrib]
  ring

end SideFlip

end GarsideBaxter.DonaldsonThomas
