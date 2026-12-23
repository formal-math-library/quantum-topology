/-
Structured bordisms glued from boxes.
-/
import Canon.Bordism.Higher.Structured

/-!
# Structures glued from boxes

A family of embedded bordisms cut down to a family of boxes is open in the whole family and has
the same vertical tangent spaces. So structures on parts over boxes that cover the family and
agree over the overlaps glue to one structure on it, whose graph is the union of the graphs.

## Main results

* `FusionFieldTheory.exists_strSimplex_of_cover`: **the glued structure.**
-/

open Bundle Set HigherBord

noncomputable section

namespace FusionFieldTheory

variable {r n d l : ℕ} {k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- **The glued structure.** Structured simplices on parts over boxes of one simplex of bordisms,
covering it and agreeing over the boxes of each other, are the parts of one structure on it. -/
theorem exists_strSimplex_of_cover (τ : PBordSimplex r n d k l) {ι : Type} {k' : ι → Fin d → ℕ}
    (σ : ∀ b : ι, StrSimplex F E r n d (k' b) l)
    (hM : ∀ b, (σ b).M = τ.M ∩ Prod.snd ⁻¹' boxFamily (σ b).I)
    (hcov : τ.M ⊆ ⋃ b, (σ b).M)
    (hagree : ∀ b c, (σ b).graphInf ∩ {z | z.1.1.2 ∈ boxFamily (σ c).I} ⊆ (σ c).graphInf) :
    ∃ σ' : StrSimplex F E r n d k l, σ'.I = τ.I ∧ σ'.graphInf = ⋃ b, (σ b).graphInf := by
  have hbox : ∀ b x, x ∈ (σ b).M → x.2 ∈ boxFamily (σ b).I := fun b => (σ b).subset_box
  have hvert : ∀ b x, x ∈ (σ b).M → verticalSpace τ.M x = verticalSpace (σ b).M x :=
    fun b x hx => by rw [hM b, verticalSpace_inter_box τ.M _ (hbox b x hx)]
  have heq : ∀ b c (q : verticalBundle (σ b).M) (q' : verticalBundle (σ c).M), q.1 = q'.1 →
      (σ b).total q = (σ c).total q' := fun b c q q' h => by
    have hc : q.1.1.2 ∈ boxFamily (σ c).I := by rw [h]; exact hbox c _ q'.2.1
    obtain ⟨w, hw⟩ := hagree b c ⟨⟨q, rfl⟩, hc⟩
    have h₁ : w.1.1 = q.1.1 := Total.toInf_injective (congrArg (fun z => z.1.1) hw)
    have h₂ : w.1.2.1 = q.1.2.1 := extendZero_injective r (congrArg (fun z => z.1.2.1) hw)
    have h₃ : w.1.2.2 = q.1.2.2 := congrArg (fun z => z.1.2.2) hw
    rw [← (σ c).total_congr ((Prod.ext h₁ (Prod.ext h₂ h₃)).trans h)]
    exact (congrArg Prod.snd hw).symm
  -- the part through a point
  choose idx hidx using fun x : τ.M => mem_iUnion.1 (hcov x.2)
  let tot : verticalBundle τ.M → TotalSpace F E := fun p => (σ (idx ⟨p.1.1, p.2.1⟩)).total
    ⟨p.1, hidx _, hvert _ _ (hidx ⟨p.1.1, p.2.1⟩) ▸ p.2.2⟩
  have hcont : Continuous tot := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hcov p.2.1)
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r (σ b).I
    let U : Set (verticalBundle τ.M) := {p' | p'.1.1.toAmbient ∈ W}
    have hU : IsOpen U :=
      hWo.preimage (Total.continuous_toAmbient.comp (continuous_fst.comp continuous_subtype_val))
    have hmem : ∀ p' ∈ U, p'.1 ∈ verticalBundle (σ b).M := fun p' hp' => by
      have h : p'.1.1 ∈ (σ b).M := by rw [hM b]; exact ⟨p'.2.1, (hW _).1 hp'⟩
      exact ⟨h, hvert b _ h ▸ p'.2.2⟩
    have hon : ContinuousOn tot U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : U.domRestrict tot = fun p' : U =>
          (σ b).total (⟨p'.1.1, hmem p'.1 p'.2⟩ : verticalBundle (σ b).M) := by
        funext p'
        exact heq _ b _ _ rfl
      rw [he]
      exact (σ b).continuous_total.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    exact hon.continuousAt (hU.mem_nhds ((hW _).2 (hbox b _ hb)))
  have hbase : Continuous fun x : τ.M => (σ (idx x)).base ⟨x.1, hidx x⟩ :=
    (FiberBundle.continuous_proj F E).comp (hcont.comp
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk
        fun x : τ.M => (show (x.1, 0) ∈ verticalBundle τ.M from ⟨x.2, Submodule.zero_mem _⟩)))
  refine ⟨StrSimplex.ofContinuous τ (fun x => (σ (idx x)).base ⟨x.1, hidx x⟩) hbase
    (fun x => (LinearEquiv.ofEq _ _ (hvert _ _ (hidx x))).trans ((σ (idx x)).triv ⟨x.1, hidx x⟩))
    hcont, rfl, ?_⟩
  ext z
  rw [mem_iUnion]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨idx ⟨q.1.1, q.2.1⟩, ⟨q.1, hidx _, hvert _ _ (hidx ⟨q.1.1, q.2.1⟩) ▸ q.2.2⟩,
      Prod.ext rfl rfl⟩
  · rintro ⟨b, q, rfl⟩
    have hx : q.1.1 ∈ τ.M := ((hM b).subset q.2.1).1
    have hv : q.1.2 ∈ verticalSpace τ.M q.1.1 := (hvert b _ q.2.1).symm ▸ q.2.2
    exact ⟨⟨q.1, hx, hv⟩, Prod.ext rfl
      (heq (idx ⟨q.1.1, hx⟩) b ⟨q.1, hidx _, hvert _ _ (hidx ⟨q.1.1, hx⟩) ▸ hv⟩ q rfl)⟩

end FusionFieldTheory
