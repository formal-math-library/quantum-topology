import Canon.CobordismProgram.FreeBoundary
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.NonemptyFibre
import Canon.Lemmas.Bordism.Higher.StrBox

/-!
# Objects of the framed bordisms with free boundary

An object of the framed bordisms of dimension `n + 1` with free boundary in `n + 1` directions has
no point on the free boundary: a tangent vector there that leaves the boundary would have to vanish,
since it has no component in the directions.  So a family of objects that is empty over one
parameter is empty, and no path joins an empty object to another one.

## Main results

* `FreeBoundary.eq_zero_of_mem_verticalSpace`: a vertical tangent vector is determined by its
  components in the directions.
* `FreeBoundary.extendZero_ne_zero`: no point lies on the hyperplane.
* `FreeBoundary.eq_empty_iff_of_π₀_mk_eq`: emptiness depends on the component only.
-/

open CategoryTheory Opposite Bundle Simplicial

noncomputable section

namespace FurtherTheory.FreeBoundary

open HigherCat HigherBord CobordismProgram

variable {r n l m : ℕ} {k : Fin (n + 1) → ℕ}

/-- At a point over an interval of the first direction a vertical tangent vector of a family of
bordisms with as many directions as their dimension vanishes when its components in the directions
do. -/
theorem eq_zero_of_mem_verticalSpace (σ : PBordSimplex r (n + 1) (n + 1) k l)
    {x : Total r (n + 1) l} (hx : x ∈ σ.M) {j} (h₁ : (σ.I 0).a j x.2.2 ≤ x.2.1 0)
    (h₂ : x.2.1 0 ≤ (σ.I 0).b j x.2.2) {v : (Fin r → ℝ) × (Fin (n + 1) → ℝ)}
    (hv : v ∈ verticalSpace σ.M x) (h : v.2 = 0) : v = 0 := by
  let f : verticalSpace σ.M x →ₗ[ℝ] Fin (n + 1) → ℝ :=
    LinearMap.snd ℝ _ _ ∘ₗ (verticalSpace σ.M x).subtype
  have hf : Function.Surjective f := fun w => by
    obtain ⟨hx', c, F, -, hF, -, hT⟩ := σ.cut_submersive 0 j x hx h₁ h₂
    obtain ⟨e, he, hpe⟩ := hT (fun i => w i.1, 0) ⟨trivial, Submodule.zero_mem _⟩
    have h2 : e.2.2 = 0 := congrArg Prod.snd hpe
    have h1 : e.2.1 = w := funext fun i => congrFun (congrArg Prod.fst hpe) ⟨i, Fin.zero_le i⟩
    refine ⟨⟨(e.1, e.2.1), ?_⟩, h1⟩
    show ((e.1, e.2.1, (0 : Fin (l + 1) → ℝ)) : Ambient r (n + 1) l) ∈ tangentSpace _ _
    rw [tangentSpace_eq_ker hF hx', ← h2]
    exact he
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((σ.finrank_verticalSpace hx).trans (Module.finrank_fin_fun ℝ).symm)).2 hf
  exact congrArg Subtype.val (hi (a₁ := ⟨v, hv⟩) (a₂ := 0) (h.trans (map_zero f).symm))

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- A family of objects that crosses the hyperplane transversally, also inside the cuts, does not
meet it. -/
theorem extendZero_ne_zero (σ : StrSimplex F E r (n + 1) (n + 1) k l) (hk : k 0 = 0)
    (htr : GraphInf.IsTransverse σ.I σ.graphInf) {x : Total r (n + 1) l} (hx : x ∈ σ.M) :
    extendZero r x.1 0 ≠ 0 := fun h0 => by
  obtain ⟨z, hz, hzx⟩ := σ.exists_mem_graphInf_of_mem hx
  have hb := σ.subset_box x hx 0
  have hl : Fin.last (k 0) = 0 := Fin.ext (by simp [hk])
  rw [hl] at hb
  obtain ⟨_, ⟨q, rfl⟩, hpt, hne, hbox⟩ := htr.2 0 0 z hz (by rw [hzx]; exact h0)
    (by rw [hzx]; exact hb.1.le) (by rw [hzx]; exact hb.2.le)
  have hq : q.1.1 = x := Total.toInf_injective (hpt.trans hzx)
  have hv : q.1.2 = 0 := eq_zero_of_mem_verticalSpace σ.toPBordSimplex hx hb.1.le hb.2.le
    (hq ▸ q.2.2) (funext fun i => hbox i (Fin.zero_le i))
  refine hne ?_
  show extendZero r q.1.2.1 0 = 0
  rw [hv]
  simp [extendZero]

/-- The first coordinate of the extension by zero is continuous. -/
theorem continuous_extendZero_zero (r : ℕ) : Continuous fun v : Fin r → ℝ => extendZero r v 0 := by
  unfold extendZero
  by_cases hr : 0 < r
  · simpa only [hr, dite_true] using continuous_apply _
  · simpa only [hr, dite_false] using continuous_const

/-- The part of a family of embedded bordisms over the half-space, when no point lies on the
hyperplane. -/
def halfPart {d : ℕ} {k : Fin d → ℕ} (σ : PBordSimplex r n d k l)
    (h : ∀ x ∈ σ.M, extendZero r x.1 0 ≠ 0) : PBordSimplex r n d k l :=
  have hcont : Continuous fun x : Total r d l => extendZero r x.1 0 :=
    (continuous_extendZero_zero r).comp continuous_fst
  have hcl : IsClosed {x : Total r d l | 0 ≤ extendZero r x.1 0} :=
    isClosed_le continuous_const hcont
  have key : ∀ x ∈ σ.M ∩ {x | 0 ≤ extendZero r x.1 0}, ∃ W : Set (Ambient r d l), IsOpen W ∧
      x.toAmbient ∈ W ∧ Total.toAmbient '' σ.M ∩ W =
        Total.toAmbient '' (σ.M ∩ {x | 0 ≤ extendZero r x.1 0}) ∩ W := fun x hx => by
    refine ⟨{e | 0 < extendZero r e.1 0}, isOpen_lt continuous_const
      ((continuous_extendZero_zero r).comp continuous_fst),
      lt_of_le_of_ne hx.2 (h x hx.1).symm, Set.ext fun e => ⟨?_, ?_⟩⟩
    · rintro ⟨⟨y, hy, rfl⟩, hyW⟩
      exact ⟨⟨y, ⟨hy, (show 0 < extendZero r y.1 0 from hyW).le⟩, rfl⟩, hyW⟩
    · rintro ⟨⟨y, hy, rfl⟩, hyW⟩
      exact ⟨⟨y, hy.1, rfl⟩, hyW⟩
  { I := σ.I
    M := σ.M ∩ {x | 0 ≤ extendZero r x.1 0}
    subset_box := fun x hx => σ.subset_box x hx.1
    isBounded := σ.isBounded.subset (Set.image_mono fun _ hx => hx.1)
    isClosed := fun x hx hbox => ⟨σ.isClosed x (closure_mono (fun _ h => h.1) hx) hbox,
      closure_minimal (fun _ h => h.2) hcl hx⟩
    proper := fun K hK hKc => by
      rw [Set.inter_right_comm]
      exact (σ.proper K hK hKc).inter_right hcl
    submersion := fun x hx => by
      obtain ⟨W, hW, hxW, he⟩ := key x hx
      exact (σ.submersion x hx.1).congr_inter hW hxW he
    cut_submersive := fun i j x hx h₁ h₂ => by
      obtain ⟨W, hW, hxW, he⟩ := key x hx
      exact (σ.cut_submersive i j x hx.1 h₁ h₂).congr_inter hW hxW he }

/-- A family of objects with free boundary is empty when it is empty over the image of a map of
extended simplices. -/
theorem inter_halfSpace_eq_empty (σ : StrSimplex F E r (n + 1) (n + 1) k l) (hk : k 0 = 0)
    (htr : GraphInf.IsTransverse σ.I σ.graphInf) (f : Fin (m + 1) → Fin (l + 1))
    (h : GraphInf.map f ⁻¹' (σ.graphInf ∩ GraphInf.halfSpace F E (n + 1) l) = ∅) :
    σ.graphInf ∩ GraphInf.halfSpace F E (n + 1) l = ∅ := by
  let τ := halfPart σ.toPBordSimplex fun x hx => extendZero_ne_zero σ hk htr hx
  have hτ : τ.M = ∅ := by
    refine (τ.spatial_M_eq_empty_iff (Nat.succ_pos n) hk f).1
      (Set.eq_empty_of_forall_notMem fun x hx => ?_)
    have hx : Total.map f x ∈ σ.M ∩ {x | 0 ≤ extendZero r x.1 0} := hx
    obtain ⟨z, hz, hzx⟩ := σ.exists_mem_graphInf_of_mem hx.1
    have hx' : ((x.toInf, z.1.2), z.2) ∈
        GraphInf.map f ⁻¹' (σ.graphInf ∩ GraphInf.halfSpace F E (n + 1) l) := by
      have he : GraphInf.map f ((x.toInf, z.1.2), z.2) = z :=
        Prod.ext (Prod.ext hzx.symm rfl) rfl
      refine ⟨?_, hx.2⟩
      rw [he]
      exact hz
    rw [h] at hx'
    exact hx'
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨⟨q, rfl⟩, hq⟩
  have hq' : q.1.1 ∈ τ.M :=
    show q.1.1 ∈ σ.M ∩ {x | 0 ≤ extendZero r x.1 0} from ⟨q.2.1, hq⟩
  rw [hτ] at hq'
  exact hq'

/-- Whether an object of the framed bordisms with free boundary is empty depends on its component
only. -/
theorem eq_empty_iff_of_π₀_mk_eq {K : Fin (n + 1) → SimplexCategory} (hK : (K 0).len = 0)
    {p p' : (((freeBoundaryBord n).obj (m : ℕ)).obj (op K)) _⦋0⦌}
    (h : SSet.π₀.mk p = SSet.π₀.mk p') (β : Fin m) : p.1.1.2 β = ∅ ↔ p'.1.1.2 β = ∅ := by
  have key : ∀ (e : (((freeBoundaryBord n).obj (m : ℕ)).obj (op K)) _⦋1⦌)
      (f : Fin 1 → Fin 2), GraphInf.map f ⁻¹' e.1.1.2 β = ∅ ↔ e.1.1.2 β = ∅ := by
    rintro ⟨⟨⟨I, G⟩, ⟨⟨I', Q⟩, ⟨r, hr⟩, -⟩, hI, htr, hG⟩, -⟩ f
    obtain rfl : I' = I := hI
    obtain ⟨σ, rfl, hσ⟩ := hr β
    have hGβ : G β = σ.graphInf ∩ GraphInf.halfSpace _ _ (n + 1) 1 := (hG β).trans (by rw [hσ])
    refine ⟨fun he => ?_, fun he => ?_⟩
    · refine hGβ.trans (inter_halfSpace_eq_empty σ hK ?_ f ?_)
      · rw [hσ]
        exact htr β
      · rw [← hGβ]
        exact he
    · show GraphInf.map f ⁻¹' G β = ∅
      rw [show G β = ∅ from he]
      rfl
  refine iff_of_eq (congrArg (SSet.π₀.lift (fun p : (((freeBoundaryBord n).obj
    (m : ℕ)).obj (op K)) _⦋0⦌ => p.1.1.2 β = ∅) fun p p' e => ?_) h)
  exact (congrArg (fun p : (((freeBoundaryBord n).obj (m : ℕ)).obj (op K)) _⦋0⦌ =>
    p.1.1.2 β = ∅) e.src_eq).symm.trans ((propext ((key e.edge _).trans (key e.edge _).symm)).trans
      (congrArg (fun p : (((freeBoundaryBord n).obj (m : ℕ)).obj (op K)) _⦋0⦌ =>
        p.1.1.2 β = ∅) e.tgt_eq))

end FurtherTheory.FreeBoundary
