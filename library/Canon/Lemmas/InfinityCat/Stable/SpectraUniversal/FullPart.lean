import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.Stable.DiagramExtension

/-!
# Restrictions of full parts that are trivial fibrations

A map restricted to a full part of its source, all of whose vertices are initial over it and
which meets the fibre of every vertex, is a trivial fibration.  The example is restriction of
diagrams on a cylinder to the end `1`, on the diagrams with initial values at the end `0`: for a
pointed `∞`-category this says that forgetting base points is an equivalence.

## Main results

* `InfinityCat.hasLiftingProperty_fullSubcomplex_of_isInitialOver`: the criterion.
* `InfinityCat.isInitialExtension_ι₁_of_isStronglyInitial`: diagrams with initial start.
* `InfinityCat.exists_extension_ι₁_of_isStronglyInitial`: such diagrams exist over every end.
* `InfinityCat.hasLiftingProperty_initialStart`: the example.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {Z S B C : SSet.{u}}

/-- A map restricted to a full part of initial vertices over it that meets every fibre lifts
against the boundary inclusions. -/
theorem hasLiftingProperty_fullSubcomplex_of_isInitialOver {π : Z ⟶ S} {P : Set (Z _⦋0⦌)}
    (hP : ∀ z ∈ P, IsInitialOver π z) (hsurj : ∀ c : S _⦋0⦌, ∃ z ∈ P, π.app _ z = c) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((fullSubcomplex Z P).ι ≫ π) := by
  refine hasLiftingProperty_boundary_of_isInitialOver (fun z k σ τ w hz => ?_) (fun c => ?_) n
  · obtain ⟨l, hl, hlπ⟩ := hP z.1 ((vertex_mem_fullSubcomplex_iff _).1 z.2) k
      (σ ≫ (fullSubcomplex Z P).ι) τ (by rw [Category.assoc, w]) (congrArg Subtype.val hz)
    have hrange : Subcomplex.range l ≤ fullSubcomplex Z P := range_le_fullSubcomplex _ fun y => by
      have hy : y ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        simp [boundary_obj_eq_univ]
      have e := congrArg (fun φ => φ.app _ ⟨y, hy⟩) hl
      exact e.symm ▸ (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨y, hy⟩).2
    refine ⟨Subcomplex.lift l hrange, ?_, by rw [Subcomplex.lift_ι_assoc, hlπ]⟩
    rw [← cancel_mono (fullSubcomplex Z P).ι, Category.assoc, Subcomplex.lift_ι, hl]
  · obtain ⟨z, hz, hzc⟩ := hsurj c
    exact ⟨⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩, hzc⟩

/-- A simplex of the cylinder outside the end `1` starts at the end `0`. -/
theorem exists_eq_zero_of_notMem_range_ι₁ {m : ℕ} {b : (B ⊗ Δ[1] : SSet.{u}) _⦋m⦌}
    (hb : b ∉ (Subcomplex.range (ι₁ : B ⟶ B ⊗ Δ[1])).obj (op ⦋m⦌)) :
    (B ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op b =
      (B.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op b.1, stdSimplex.obj₀Equiv.symm 0) := by
  have h0 : stdSimplex.asOrderHom b.2 0 = 0 := by
    by_contra h
    refine hb ⟨b.1, Prod.ext rfl (stdSimplex.ext _ _ fun l => ?_)⟩
    exact (by decide : ∀ i j : Fin 2, i ≠ 0 → i ≤ j → (1 : Fin 2) = j) _ _ h
      ((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le l))
  exact Prod.ext rfl (stdSimplex.ext _ _ fun _ => h0)

/-- A diagram on a cylinder whose values at the end `0` are strongly initial is an initial
extension of its restriction to the end `1`. -/
theorem isInitialExtension_ι₁_of_isStronglyInitial {z : B ⊗ Δ[1] ⟶ C}
    (hz : ∀ b : B _⦋0⦌, IsStronglyInitial (z.app _ (b, stdSimplex.obj₀Equiv.symm 0))) :
    IsInitialExtension (ι₁ : B ⟶ B ⊗ Δ[1]) z := by
  let R : (B ⊗ Δ[1] : SSet.{u}).Subcomplex := Subcomplex.range (ι₁ : B ⟶ B ⊗ Δ[1])
  have h : IsInitialExtension R.ι z := isInitialExtension_of_isStronglyInitial fun m b hb => by
    rw [exists_eq_zero_of_notMem_range_ι₁ hb]
    exact hz _
  have : Mono (ι₁ : B ⟶ B ⊗ Δ[1]) := (SplitMono.mk (fst B Δ[1]) (lift_fst _ _)).mono
  have : IsIso (Subcomplex.toRange (ι₁ : B ⟶ B ⊗ Δ[1])) := inferInstance
  refine IsInitialExtension.of_isPushout (g := 𝟙 _) (f := inv (Subcomplex.toRange ι₁))
    (IsPushout.of_horiz_isIso ⟨?_⟩) (by rwa [Category.id_comp])
  rw [Category.comp_id, IsIso.inv_comp_eq, Subcomplex.toRange_ι]

/-- Every diagram extends to the cylinder, with the constant value at a strongly initial vertex
at the end `0`. -/
theorem exists_extension_ι₁_of_isStronglyInitial {z₀ : C _⦋0⦌} (h₀ : IsStronglyInitial z₀)
    (y : B ⟶ C) :
    ∃ H : B ⊗ Δ[1] ⟶ C, ι₁ ≫ H = y ∧
      ∀ b : B _⦋0⦌, H.app _ (b, stdSimplex.obj₀Equiv.symm 0) = z₀ := by
  let P : (B ⊗ Δ[1] : SSet.{u}).Subcomplex := Subcomplex.range (ι₀ : B ⟶ B ⊗ Δ[1])
  let Q : (B ⊗ Δ[1] : SSet.{u}).Subcomplex := Subcomplex.range (ι₁ : B ⟶ B ⊗ Δ[1])
  obtain ⟨f, hfP, hfQ⟩ := exists_glue P Q (P ⊔ Q) le_rfl (const z₀) (Q.ι ≫ fst _ _ ≫ y)
    fun d x hP hQ => by
      obtain ⟨⟨a, rfl⟩, ⟨c, hc⟩⟩ := And.intro hP hQ
      have e : (1 : Fin 2) = 0 :=
        congrArg (fun w : (B ⊗ Δ[1] : SSet.{u}).obj d => stdSimplex.asOrderHom w.2 0) hc
      exact absurd e (by decide)
  have hA : ∀ w : (B ⊗ Δ[1] : SSet.{u}) _⦋0⦌, w ∈ (P ⊔ Q).obj (op ⦋0⦌) := by
    rintro ⟨b, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact Or.inl ⟨b, ι₀_app_zero b⟩
    · exact Or.inr ⟨b, ι₁_app_zero b⟩
  obtain ⟨H, hH, -⟩ := SSet.EdgeExtension.exists_lift_of_boundaries
    (stdSimplex.isTerminalObj₀.from C) hA f (stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun m b _ hb a _ ha => by
      have hbQ := fun h => hb (Or.inr h)
      obtain ⟨τ, hτ⟩ := h₀ m a (by
        refine (ha 0).trans ?_
        refine (hfP _ _ _ ?_).trans (SSet.const_app_vertex _ _)
        rw [exists_eq_zero_of_notMem_range_ι₁ hbQ]
        exact ⟨_, ι₀_app_zero _⟩)
      exact ⟨τ, hτ, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨H, ?_, fun b => ?_⟩
  · ext d b
    have e := congrArg (fun φ => φ.app d ⟨(ι₁ : B ⟶ B ⊗ Δ[1]).app d b, Or.inr ⟨b, rfl⟩⟩) hH
    exact e.trans (hfQ d _ _ ⟨b, rfl⟩)
  · have hb : ((b, stdSimplex.obj₀Equiv.symm 0) : (B ⊗ Δ[1] : SSet.{u}) _⦋0⦌) ∈
        P.obj (op ⦋0⦌) := ⟨b, ι₀_app_zero b⟩
    have e := congrArg (fun φ => φ.app _ ⟨_, (Or.inl hb : _ ∈ (P ⊔ Q).obj (op ⦋0⦌))⟩) hH
    exact e.trans ((hfP _ _ _ hb).trans (SSet.const_app_vertex _ _))

/-- Restriction to the end `1` is a trivial fibration on the diagrams on a cylinder whose values
at the end `0` are strongly initial, when some vertex is strongly initial. -/
theorem hasLiftingProperty_initialStart {z₀ : C _⦋0⦌} (h₀ : IsStronglyInitial z₀) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((fullSubcomplex ((ihom (B ⊗ Δ[1])).obj C) {G | ∀ b : B _⦋0⦌, IsStronglyInitial
          (((homVertexEquiv (B ⊗ Δ[1]) C).symm G).app _
            (b, stdSimplex.obj₀Equiv.symm 0))}).ι ≫
        (MonoidalClosed.pre (ι₁ : B ⟶ B ⊗ Δ[1])).app C) := by
  refine hasLiftingProperty_fullSubcomplex_of_isInitialOver (fun G hG => ?_) (fun c => ?_) n
  · have h := isInitialExtension_ι₁_of_isStronglyInitial hG
    rwa [IsInitialExtension, Equiv.apply_symm_apply] at h
  · obtain ⟨H, hH, hH₀⟩ := exists_extension_ι₁_of_isStronglyInitial (B := B) h₀
      ((homVertexEquiv B C).symm c)
    exact ⟨homVertexEquiv _ _ H, fun b => by rw [Equiv.symm_apply_apply, hH₀]; exact h₀,
      (pre_app_homVertexEquiv _ H).trans (by rw [hH, Equiv.apply_symm_apply])⟩

end InfinityCat
