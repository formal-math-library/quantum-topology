import Canon.Lemmas.InfinityCat.Filtered.Eventual
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.Filtered.FiniteReplacement
import Canon.Lemmas.TangleGeneral.Fibration.Trivial
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Totals of left fibrations over filtered bases

Let `B` be a Kan complex, `K` a simplicial set in which every finite diagram is joined to a
constant one by a homotopy, and `q : X ⟶ B ⊗ K` a left fibration with `X ⟶ B` a weak equivalence.
Then every lifting problem on a finite pair is solved after transport along one edge of `K`.

Let `X ⟶ T X ⟶ B` be the factorisation into an anodyne extension and a Kan fibration, and `R` the
colimit of the `T D` for the finite `D ⊆ X`. Then `T X ⟶ B` is a trivial fibration and maps to `R`
over `B`; so a problem is solved in some `T D`. A cone on the finite diagram `D` in `K` transports
`D` into the fibre over one vertex, which is Kan fibred over `B`, so `T D` follows it there.

## Main results

* `SSet.Eventual.solvable_of_isWeakEquivalence`: the statement.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace SSet

/-- A homotopy of the point is an edge. -/
theorem exists_edge_of_pointHomotopy {K : SSet.{u}} {k k' : K _⦋0⦌}
    (G : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ K) (h₀ : ι₀ ≫ G = const k) (h₁ : ι₁ ≫ G = const k') :
    ∃ e : Edge k k', ∀ M : SSet.{u},
      stdSimplex.isTerminalObj₀.from M ▷ Δ[1] ≫ G = snd _ _ ≫ e.toMap := by
  let φ : Δ[1] ⟶ K := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ G
  have e₀ : stdSimplex.δ (1 : Fin 2) ≫ φ = const k := by
    rw [← h₀, ← Category.assoc]
    refine congrArg (· ≫ G) (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    rw [Category.assoc, lift_snd, Category.comp_id, ι₀_snd, stdSimplex.δ_one_eq_const]
  have e₁ : stdSimplex.δ (0 : Fin 2) ≫ φ = const k' := by
    rw [← h₁, ← Category.assoc]
    refine congrArg (· ≫ G) (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    rw [Category.assoc, lift_snd, Category.comp_id, ι₁_snd, stdSimplex.δ_zero_eq_const]
  refine ⟨Edge.mk (yonedaEquiv φ) ?_ ?_, fun M => ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, e₀, yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, e₁, yonedaEquiv_const]
  · change _ = snd _ _ ≫ yonedaEquiv.symm (yonedaEquiv φ)
    rw [Equiv.symm_apply_apply, ← Category.assoc]
    refine congrArg (· ≫ G) (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]

namespace Eventual

/-- A finite diagram constant on the image of `i` has a cone constant there. -/
theorem exists_relative_cone {K M S : SSet.{u}} [M.Finite] [S.Finite]
    (hK : ∀ (S : SSet.{u}) [S.Finite] (s : S ⟶ K), ∃ (v : K _⦋0⦌) (H : S ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (i : M ⟶ S) (s : S ⟶ K) {k : K _⦋0⦌} (hs : i ≫ s = const k) :
    ∃ (k' : K _⦋0⦌) (e : Edge k k') (H : S ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const k' ∧ i ▷ Δ[1] ≫ H = snd _ _ ≫ e.toMap := by
  have : (pushout i (stdSimplex.isTerminalObj₀.from M)).Finite :=
    finite_of_isColimit (colimit.isColimit (span i (stdSimplex.isTerminalObj₀.from M))) <| by
      rintro (_ | _ | _) <;> dsimp <;> infer_instance
  obtain ⟨k', G, hG₀, hG₁⟩ := hK _ (pushout.desc s (const k)
    (by rw [hs, comp_const]) : pushout i (stdSimplex.isTerminalObj₀.from M) ⟶ K)
  obtain ⟨e, he⟩ := exists_edge_of_pointHomotopy (k := k) (k' := k')
    (pushout.inr i (stdSimplex.isTerminalObj₀.from M) ▷ _ ≫ G)
    (by rw [ι₀_comp_assoc, hG₀, pushout.inr_desc])
    (by rw [ι₁_comp_assoc, hG₁, comp_const])
  refine ⟨k', e, pushout.inl i _ ▷ _ ≫ G, by rw [ι₀_comp_assoc, hG₀, pushout.inl_desc],
    by rw [ι₁_comp_assoc, hG₁, comp_const], ?_⟩
  rw [← he M, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, pushout.condition]

/-- A left fibration extends a map over one vertex of `K` along an anodyne extension, when `B` is
a Kan complex. -/
theorem exists_extension_anodyne {X B K : SSet.{u}} [KanComplex B] {q : X ⟶ B ⊗ K}
    (hq : leftFibrations q) {A T : SSet.{u}} {j : A ⟶ T} (hj : anodyneExtensions j) (w : T ⟶ B)
    (k : K _⦋0⦌) (c : A ⟶ X) (hc : c ≫ q = lift (j ≫ w) (const k)) :
    ∃ l : T ⟶ X, j ≫ l = c ∧ l ≫ q = lift w (const k) := by
  let g : B ⟶ B ⊗ K := lift (𝟙 B) (const k)
  have := leftFibrations.fibration_of_kanComplex
    (q := pullback.snd q g) (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback q g) hq)
  have : HasLiftingProperty j (pullback.snd q g) :=
    hj _ ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  have sq : CommSq (pullback.lift c (j ≫ w) (by rw [hc]; simp [g])) j (pullback.snd q g) w :=
    ⟨pullback.lift_snd _ _ _⟩
  refine ⟨sq.lift ≫ pullback.fst q g, by rw [sq.fac_left_assoc, pullback.lift_fst], ?_⟩
  rw [Category.assoc, pullback.condition, sq.fac_right_assoc]
  simp [g]

/-- Over a Kan complex and a filtered base, a left fibration whose total is weakly equivalent to
the Kan complex solves every problem on a finite pair. -/
theorem solvable_of_isWeakEquivalence {X B K : SSet.{u}} [KanComplex B] {q : X ⟶ B ⊗ K}
    (hq : leftFibrations q)
    (hK : ∀ (S : SSet.{u}) [S.Finite] (s : S ⟶ K), ∃ (v : K _⦋0⦌) (H : S ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hw : HigherCat.IsWeakEquivalence (q ≫ fst _ _))
    {M N : SSet.{u}} [N.Finite] {i : M ⟶ N} [Mono i] {v : N ⟶ B} {k : K _⦋0⦌} {u : M ⟶ X}
    (hu : u ≫ q = lift (i ≫ v) (const k)) : Solvable q i v k u := by
  have : M.Finite := finite_of_mono i
  let p : X ⟶ B := q ≫ fst _ _
  obtain ⟨R, pR, toR, hfib, htoRp, -, hfin⟩ := exists_finite_replacement p
  -- the replacement of `X` is a trivial fibration over `B` and maps to `R`
  let data := MorphismProperty.functorialFactorizationData J.{u}.rlp.llp J.{u}.rlp
  let ηX : X ⟶ data.Z.obj (Arrow.mk p) := data.i.app (Arrow.mk p)
  let πX : data.Z.obj (Arrow.mk p) ⟶ B := data.p.app (Arrow.mk p)
  have hfac : ηX ≫ πX = p := data.fac_app
  have hηX : anodyneExtensions ηX := data.hi _
  have : Fibration πX := (HomotopicalAlgebra.fibration_iff _).2 (data.hp _)
  have htriv := TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence (p := πX)
    ((HigherCat.IsWeakEquivalence.of_anodyneExtensions hηX).of_comp_left
      (by rw [hfac]; exact hw))
  have : HasLiftingProperty ηX pR := hηX _ ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  have sqR : CommSq toR ηX pR πX := ⟨by rw [htoRp, hfac]⟩
  have := htriv i (MorphismProperty.monomorphisms.infer_property i)
  have sqN : CommSq (u ≫ ηX) i πX v := ⟨by
    rw [Category.assoc, hfac, ← Category.assoc, hu, lift_fst]⟩
  -- a stage `D` containing the problem and the solution
  obtain ⟨D, uD, T, η, ι, t, huD, hη, hηι, htι, hti⟩ :=
    hfin M N i u (sqN.lift ≫ sqR.lift) (by
      rw [sqN.fac_left_assoc, Category.assoc, sqR.fac_left])
  have hπ : η ≫ ι ≫ pR = D.1.ι ≫ p := by rw [reassoc_of% hηι, htoRp]
  have htπ : t ≫ ι ≫ pR = v := by
    rw [reassoc_of% htι, sqR.fac_right, sqN.fac_right]
  -- transport `D` into the fibre over one vertex
  obtain ⟨k', e, H, hH₀, hH₁, hHe⟩ := exists_relative_cone hK uD (D.1.ι ≫ q ≫ snd _ _) (k := k)
    (by rw [reassoc_of% huD, ← Category.assoc, hu, lift_snd])
  obtain ⟨G, hG, -, hG₀⟩ := hq.exists_homotopy_lift (⊥ : (D.1 : SSet.{u}).Subcomplex).ι
    (lift (fst _ _ ≫ D.1.ι ≫ p) H) ((⊥ : (D.1 : SSet.{u}).Subcomplex).ι ▷ _ ≫ fst _ _ ≫ D.1.ι)
    D.1.ι (by ext n ⟨⟨_, hx⟩, _⟩ <;> exact hx.elim)
    (by
      apply CartesianMonoidalCategory.hom_ext
      · simp [p]
      · simp [hH₀])
    (by ext n ⟨_, hx⟩; exact hx.elim)
  have hc : (ι₁ ≫ G) ≫ q = lift (η ≫ ι ≫ pR) (const k') := by
    rw [Category.assoc, hG, comp_lift, ι₁_fst_assoc, hH₁, hπ]
  obtain ⟨l, hl, hlq⟩ := exists_extension_anodyne hq hη (ι ≫ pR) k' (ι₁ ≫ G) hc
  refine .step e (uD ▷ _ ≫ G) ?_ (by rw [ι₀_comp_assoc, hG₀, huD]) ?_
  · rw [Category.assoc, hG, comp_lift, whiskerRight_fst_assoc, hHe, reassoc_of% huD]
    simp only [p]
    rw [reassoc_of% hu, lift_fst]
  · have h : uD ≫ ι₁ ≫ G = i ≫ t ≫ l := by
      rw [reassoc_of% hti]
      exact congrArg (uD ≫ ·) hl.symm
    rw [ι₁_comp_assoc, h]
    exact .base _ (by rw [Category.assoc, hlq, comp_lift, htπ, comp_const])

end Eventual

end SSet
