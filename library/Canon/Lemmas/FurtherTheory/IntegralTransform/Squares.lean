import Canon.Lemmas.FurtherTheory.IntegralTransform.MonoidalSpans

/-!
# The data of an integral transform are determined by object and kernel

Let `E` be a monoidal infinity-category.  A square of an integral transform is a family over
`[n + 2]` with the families in which the kernel is left out, in which the marked object is tensored
with the kernel, and in which both are left out.  By the Segal condition and pushforward it is
determined by the object and the kernel, so there is a square for every object and every kernel,
essentially one.

## Main results

* `FurtherTheory.IntegralTransform.exists_square`: squares extend with given inputs.
* `FurtherTheory.IntegralTransform.trivialFibrations_transformData`: the data of a transform are
  trivially fibred over the pairs of an object and a kernel.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat
open MonoidalClosed (curry uncurry curry_uncurry uncurry_curry curry_natural_left
  curry_natural_right uncurry_natural_left uncurry_natural_right uncurry_injective)

namespace FurtherTheory.IntegralTransform

/-- A family of coCartesian edges over the boundary of a simplex extends, with given starts, over
a family of coCartesian edges of the base of an isofibration. -/
theorem exists_edges_over {X Y : SSet.{u}} {D : Type u} [Category.{0} D] {φ : X ⟶ Y}
    {q : Y ⟶ nerve D} (hφ : InfinityCat.IsIsofibration φ) (hq : IsCoCartesianFibration q)
    (hX : IsCoCartesianFibration (φ ≫ q))
    (hmap : ∀ e : X _⦋1⦌, IsCoCartesianEdge (φ ≫ q) e → IsCoCartesianEdge q (φ.app _ e)) {n : ℕ}
    (a : ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (s : Δ[n] ⟶ X) (H : Δ[n] ⟶ (ihom (Δ[1] : SSet.{u})).obj Y)
    (has : a ≫ arrowEnd X 0 = (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ s)
    (haH : a ≫ (ihom (Δ[1] : SSet.{u})).map φ = (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ H)
    (hsH : s ≫ φ = H ≫ arrowEnd Y 0)
    (hHc : ∀ x, IsCoCartesianEdge q (ihomEdge (H.app _ x)))
    (hac : ∀ x, IsCoCartesianEdge (φ ≫ q) (ihomEdge (a.app _ x))) :
    ∃ M : Δ[n] ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ M = a ∧ M ≫ arrowEnd X 0 = s ∧
        M ≫ (ihom (Δ[1] : SSet.{u})).map φ = H ∧
        ∀ x, IsCoCartesianEdge (φ ≫ q) (ihomEdge (M.app _ x)) := by
  have := hφ.2.2.1
  match n with
  | 0 =>
    have hv : ∀ {Z : SSet.{u}} (g : Δ[0] ⟶ Z) (x : (Δ[0] : SSet.{u}) _⦋0⦌),
        g.app _ x = SSet.yonedaEquiv g := fun g x =>
      congrArg (g.app _) (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
    obtain ⟨f, hf₁, hf, -, hfc⟩ := exists_isCoCartesianEdge_lift_over hφ hq hX hmap
      (SSet.yonedaEquiv s) (ihomEdge (SSet.yonedaEquiv H)) (by
        rw [ihomEdge_δ_one_eq, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, hsH]
        rfl) (by
        rw [← hv H (stdSimplex.obj₀Equiv.symm 0)]
        exact hHc _)
    let M : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
      curry (fst _ _ ≫ SSet.yonedaEquiv.symm f)
    have hM : ihomEdge (SSet.yonedaEquiv M) = f := by
      rw [← hv M (stdSimplex.obj₀Equiv.symm 0), ihomEdge_app, uncurry_curry, lift_fst_assoc,
        Category.id_comp, Equiv.apply_symm_apply]
    refine ⟨M, ?_, SSet.yonedaEquiv.injective ?_, SSet.yonedaEquiv.injective
      (ihomEdge_injective ?_), fun x => ?_⟩
    · ext
    · rw [SSet.yonedaEquiv_comp, ← hf₁, ← hM, ihomEdge_δ_one_eq]
      rfl
    · rw [SSet.yonedaEquiv_comp, ihomEdge_ihomMap, hM, hf]
    · rwa [hv M x, hM]
  | n + 1 =>
    have hA : ∀ x : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
        x ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun x => by
      rw [boundary_obj_eq_univ 0 (n + 1)]
      exact Set.mem_univ x
    obtain ⟨l, h₁, h₂, h₃⟩ := exists_lift_homotopy_zero (p := φ) (∂Δ[n + 1]) hA (uncurry a) s
      (uncurry H) (by rw [InfinityCat.lift_const_uncurry, has])
      (by rw [← uncurry_natural_right, haH, uncurry_natural_left])
      (by rw [InfinityCat.lift_const_uncurry, hsH]) (fun m b hb hbA => by
        have h := ((isCoCartesianEdge_comp_iff_of_preserves hφ hmap _).1 (hac
          ⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b, hA _⟩)).1
        exact (congrArg (IsCoCartesianEdge φ) (ihomEdge_app a _)).mp h)
    have h₄ : (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ curry l = a := by
      rw [← curry_natural_left, h₁, curry_uncurry]
    refine ⟨curry l, h₄, ?_, ?_, fun x => ?_⟩
    · rw [curry_arrowEnd, h₂]
    · rw [← curry_natural_right, h₃, curry_uncurry]
    · have h := hac ⟨x, hA x⟩
      rw [← h₄] at h
      exact h

variable {E : SSet.{u}} {qE : E ⟶ NDelta.{u} 1}

/-- **Squares are determined by their inputs.**  A family of squares over the boundary of a simplex
extends to one with given inputs. -/
theorem exists_square (hE : IsDeltaMonoidal 1 qE) {n : ℕ}
    (a : ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ transformSquares qE)
    (m : Δ[n] ⟶ (selfTensored qE : SSet.{u})) (k : Δ[n] ⟶ (deltaUnderlying 1 qE : SSet.{u}))
    (h : a ≫ transformSquares.inputs qE = (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫
      lift (m ≫ (selfTensored qE).ι) (k ≫ (deltaUnderlying 1 qE).ι)) :
    ∃ σ : Δ[n] ⟶ transformSquares qE, (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ σ = a ∧
      σ ≫ transformSquares.inputs qE =
        lift (m ≫ (selfTensored qE).ι) (k ≫ (deltaUnderlying 1 qE).ι) := by
  have hc := hE.isCoCartesianFibration
  let i := (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
  obtain ⟨τ, hτ⟩ : ∃ τ, m ≫ selfTensored.toBase qE = τ := ⟨_, rfl⟩
  -- the module object and the edge to the kernel over the boundary
  obtain ⟨M, hMa⟩ : ∃ M, a ≫ pullback.snd _ _ = M := ⟨_, rfl⟩
  obtain ⟨r, hra⟩ : ∃ r, a ≫ pullback.fst _ _ ≫ (coCartesianArrows qE).ι = r := ⟨_, rfl⟩
  have hM : M ≫ (selfTensored (selfTensored.toBase qE)).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad qE) = i ≫ m ≫ (selfTensored qE).ι := by
    have := congrArg (· ≫ fst _ _) h
    simpa only [transformSquares.inputs, Category.assoc, lift_fst, ← hMa] using this
  have hr : r ≫ arrowEnd E 1 = i ≫ k ≫ (deltaUnderlying 1 qE).ι := by
    have := congrArg (· ≫ snd _ _) h
    simpa only [transformSquares.inputs, Category.assoc, lift_snd, ← hra] using this
  have hMτ : M ≫ selfTensored.toBase (selfTensored.toBase qE) = i ≫ τ := by
    have := congrArg (· ≫ arrowEnd E 1 ≫ qE) hM
    simp only [Category.assoc, reassoc_of% map_arrowEnd (selfTensored.toOperad qE) 1] at this
    rw [← hτ]
    exact this
  have hcond := a ≫= pullback.condition (f := (coCartesianArrows qE).ι ≫
      CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map qE))
    (g := CartesianMonoidalCategory.lift
      (selfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE)
      (selfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.lastIntervalArrow))
  have hrM : r ≫ arrowEnd E 0 = M ≫ selfTensored.source (selfTensored.toBase qE) ≫
      selfTensored.source qE := by
    have := congrArg (· ≫ fst _ _) hcond
    simpa only [Category.assoc, lift_fst, ← hra, ← hMa] using this
  have hrτ : r ≫ (ihom (Δ[1] : SSet.{u})).map qE = (i ≫ τ) ≫ NDelta.lastIntervalArrow := by
    have := congrArg (· ≫ snd _ _) hcond
    rw [← hMτ]
    simpa only [Category.assoc, lift_snd, ← hra, ← hMa] using this
  -- the spans over the boundary, and their extension
  obtain ⟨s, hsl, hsr, hsb⟩ := edgeSpans.exists_lift qE (NDelta.addMarked ≫ NDelta.markedArrow)
    NDelta.lastIntervalArrow (i ≫ τ)
    (M ≫ selfTensored.source (selfTensored.toBase qE) ≫ (selfTensored qE).ι) r (by
      rw [Category.assoc, Category.assoc, selfTensored.ι_map, reassoc_of% selfTensored.source_comp
        (p := selfTensored.toBase qE), reassoc_of% hMτ, Category.assoc]) hrτ (by
      rw [hrM, Category.assoc, Category.assoc]
      rfl) (fun x => selfTensored.isCoCartesianEdge_vertex _) (fun x => by
      rw [← hra]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((a ≫ pullback.fst _ _).app _ x).2)
  have hM₀ : M ≫ selfTensored.source (selfTensored.toBase qE) ≫ selfTensored.toOperad qE =
      i ≫ m ≫ selfTensored.source qE := by
    have := congrArg (· ≫ arrowEnd E 0) hM
    simp only [Category.assoc, map_arrowEnd (selfTensored.toOperad qE) 0] at this
    exact this
  have hτm : m ≫ selfTensored.source qE ≫ qE = τ ≫ NDelta.addMarked := by
    rw [selfTensored.source_comp, reassoc_of% hτ]
  obtain ⟨σ, hσs, hσb, hσl, hσr⟩ := exists_span_extension (trivialFibrations_toEnds_lastInterval hE)
    i s (τ := τ) (x := m ≫ selfTensored.source qE) (y := k ≫ (deltaUnderlying 1 qE).ι)
    (by rw [Category.assoc, hτm, Category.assoc, NDelta.markedArrow_arrowEnd_one, Category.comp_id])
    (by rw [Category.assoc, fibre_ι_comp, lastIntervalArrow_arrowEnd_one, comp_const, comp_const])
    hsb (by rw [reassoc_of% hsl, ← hM₀]; rfl) (by rw [reassoc_of% hsr, hr])
  obtain ⟨L, R, hLi, hRi, hL₀, hL₁, hR₁, hLp, hRp, hLc, hRc⟩ :
      ∃ L R : Δ[n] ⟶ (ihom (Δ[1] : SSet.{u})).obj E,
        i ≫ L = M ≫ selfTensored.source (selfTensored.toBase qE) ≫ (selfTensored qE).ι ∧
        i ≫ R = r ∧ L ≫ arrowEnd E 0 = R ≫ arrowEnd E 0 ∧
        L ≫ arrowEnd E 1 = m ≫ selfTensored.source qE ∧
        R ≫ arrowEnd E 1 = k ≫ (deltaUnderlying 1 qE).ι ∧
        L ≫ (ihom (Δ[1] : SSet.{u})).map qE = (τ ≫ NDelta.addMarked) ≫ NDelta.markedArrow ∧
        R ≫ (ihom (Δ[1] : SSet.{u})).map qE = τ ≫ NDelta.lastIntervalArrow ∧
        (∀ x, IsCoCartesianEdge qE (ihomEdge (L.app _ x))) ∧
        ∀ x, IsCoCartesianEdge qE (ihomEdge (R.app _ x)) :=
    ⟨σ ≫ edgeSpans.left qE _ _, σ ≫ edgeSpans.right qE _ _, by rw [reassoc_of% hσs, hsl],
      by rw [reassoc_of% hσs, hsr],
      by rw [Category.assoc, edgeSpans.left_start, Category.assoc], by rw [Category.assoc, hσl],
      by rw [Category.assoc, hσr],
      by rw [Category.assoc, edgeSpans.left_map, reassoc_of% hσb, Category.assoc],
      by rw [Category.assoc, edgeSpans.right_map, reassoc_of% hσb],
      fun x => edgeSpans.isCoCartesianEdge_left qE _ _ (σ.app _ x),
      fun x => edgeSpans.isCoCartesianEdge_right qE _ _ (σ.app _ x)⟩
  clear hσs hσb hσl hσr σ hsl hsr hsb s
  -- the object over `[n + 1]` of the extended span, and the square
  let S₀ : Δ[n] ⟶ (selfTensored qE : SSet.{u}) := Subcomplex.lift L (selfTensored.range_le L
    (by rw [hLp, reassoc_of% hL₁, hτm]) hLc)
  have hS₀ : S₀ ≫ (selfTensored qE).ι = L := Subcomplex.lift_ι _ _
  obtain ⟨N, hNi, hN₀, hNm, hNc⟩ := exists_edges_over (selfTensored.isIsofibration_toOperad hc) hc
    (selfTensored.isCoCartesianFibration_toBase hc)
    (fun _ => selfTensored.isCoCartesianEdge_toOperad_of_toBase hc)
    (M ≫ (selfTensored (selfTensored.toBase qE)).ι) S₀ (m ≫ (selfTensored qE).ι) (by
      rw [← cancel_mono (selfTensored qE).ι, Category.assoc, Category.assoc, Category.assoc, hS₀,
        hLi]
      rfl) (by rw [Category.assoc, hM]) (by
      rw [selfTensored.toOperad, reassoc_of% hS₀, hL₁, Category.assoc]
      rfl) (fun x => selfTensored.isCoCartesianEdge_vertex _)
    (fun x => selfTensored.isCoCartesianEdge_vertex _)
  have hNτ : N ≫ arrowEnd _ 1 ≫ selfTensored.toBase qE = τ := by
    rw [selfTensored.toBase, ← reassoc_of% map_arrowEnd (selfTensored.toOperad qE) 1,
      reassoc_of% hNm, ← hτ]
    rfl
  let N' : Δ[n] ⟶ (selfTensored (selfTensored.toBase qE) : SSet.{u}) :=
    Subcomplex.lift N (selfTensored.range_le N (by
      rw [hNτ, selfTensored.toBase, Functor.map_comp, reassoc_of% hNm, selfTensored.ι_map,
        reassoc_of% hτ]) hNc)
  have hN' : N' ≫ (selfTensored (selfTensored.toBase qE)).ι = N := Subcomplex.lift_ι _ _
  let R' : Δ[n] ⟶ (coCartesianArrows qE : SSet.{u}) :=
    Subcomplex.lift R (range_le_fullSubcomplex R hRc)
  have hR' : R' ≫ (coCartesianArrows qE).ι = R := Subcomplex.lift_ι _ _
  obtain ⟨σ, hσR, hσN⟩ : ∃ σ : Δ[n] ⟶ transformSquares qE,
      σ ≫ pullback.fst _ _ = R' ∧ σ ≫ pullback.snd _ _ = N' := by
    refine ⟨pullback.lift R' N' (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    · simp only [Category.assoc, lift_fst]
      rw [reassoc_of% hR', ← hL₀, ← hS₀, ← hN₀, ← hN']
      rfl
    · simp only [Category.assoc, lift_snd]
      rw [reassoc_of% hR', hRp, ← hNτ, ← hN']
      rfl
  refine ⟨σ, pullback.hom_ext ?_ ?_, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [Category.assoc, hσR, ← cancel_mono (coCartesianArrows qE).ι, Category.assoc, hR', hRi,
      ← hra, Category.assoc]
  · rw [Category.assoc, hσN, ← cancel_mono (selfTensored _).ι, Category.assoc, hN', hNi, hMa]
  · rw [transformSquares.inputs, Category.assoc, lift_fst, reassoc_of% hσN, reassoc_of% hN', hNm,
      lift_fst]
  · rw [transformSquares.inputs, Category.assoc, lift_snd, reassoc_of% hσR, reassoc_of% hR', hR₁,
      lift_snd]

variable {A B : SSet.{u}} {qB : B ⟶ NDelta.{u} 1} {f : A ⟶ B} {hB : B ⟶ E}

/-- A monoidal functor takes the objects of `B`, as tensored over `A`, to objects of `E` tensored
over itself. -/
theorem exists_image (h : IsMonoidalFunctor qB qE hB) :
    ∃ m : leftModuleOfFunctor qB f ⟶ (selfTensored qE : SSet.{u}),
      m ≫ (selfTensored qE).ι =
        leftModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB := by
  refine ⟨Subcomplex.lift _ (selfTensored.range_le _ ?_ fun x => ?_), Subcomplex.lift_ι _ _⟩
  · simp only [Category.assoc]
    rw [reassoc_of% map_arrowEnd hB 1, reassoc_of% h.1, ← Functor.map_comp, h.1,
      leftModuleOfFunctor.arrow, Category.assoc, selfTensored.ι_map, Category.assoc]
    rfl
  · rw [NatTrans.comp_app_apply, ihomEdge_ihomMap]
    exact h.2 _ (selfTensored.isCoCartesianEdge_vertex _)

/-- **The data of a transform are determined by object and kernel.**  Over a monoidal
infinity-category `E` the data of an integral transform are trivially fibred over the pairs of an
object of `B`, as tensored over `A`, and an object of `E`. -/
theorem trivialFibrations_transformData (hE : IsDeltaMonoidal 1 qE)
    (h : IsMonoidalFunctor qB qE hB) :
    trivialFibrations (pullback.fst _ _ : transformData qB f hB qE ⟶
      leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u})) := by
  obtain ⟨m, hm⟩ := exists_image (f := f) h
  rw [trivialFibrations, rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq => ?_⟩
  have hb : b ≫ ((leftModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB) ⊗ₘ
      (deltaUnderlying 1 qE).ι) = lift ((b ≫ fst _ _ ≫ m) ≫ (selfTensored qE).ι)
        ((b ≫ snd _ _) ≫ (deltaUnderlying 1 qE).ι) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, lift_fst, Category.assoc, Category.assoc, hm]
    · rw [Category.assoc, tensorHom_snd, lift_snd, Category.assoc]
  obtain ⟨σ, hσa, hσ⟩ := exists_square hE (a ≫ pullback.snd _ _) (b ≫ fst _ _ ≫ m) (b ≫ snd _ _)
    (by rw [← hb, ← reassoc_of% sq.w, pullback.condition, Category.assoc])
  refine ⟨⟨⟨pullback.lift b σ (by rw [hb, hσ]), pullback.hom_ext ?_ ?_, pullback.lift_fst _ _ _⟩⟩⟩
  · rw [Category.assoc, pullback.lift_fst, sq.w]
  · rw [Category.assoc, pullback.lift_snd, hσa]

end FurtherTheory.IntegralTransform
