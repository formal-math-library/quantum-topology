/-
The grading of the homology of a foam complex.
-/
import Canon.LinkPoly.FoamEvaluation.Homology
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The grading of the homology of a foam complex

The equivariant link homology of a drawn diagram in the bidegree `(i, j)` is the part of degree `j`
of the homology of its complex: the classes of the cycles of degree `j`.

## Main results

* `GlFoam.DrawnDiagram.exists_isInternal_foamHomology`
-/

open CategoryTheory

namespace GlFoam

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R]

/-- A map that keeps degrees commutes with taking the part of a degree. -/
theorem decompose_map_of_le {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    {P : ℤ → Submodule k A} {Q : ℤ → Submodule k B} [DirectSum.Decomposition P]
    [DirectSum.Decomposition Q] (f : A →ₗ[k] B) (hf : ∀ j, (P j).map f ≤ Q j) (x : A) (j : ℤ) :
    (DirectSum.decompose Q (f x) j : B) = f (DirectSum.decompose P x j) := by
  induction x using DirectSum.Decomposition.inductionOn P with
  | zero => simp
  | @homogeneous l m =>
    have hm : f m ∈ Q l := hf l ⟨m, m.2, rfl⟩
    by_cases h : l = j
    · subst h
      rw [DirectSum.decompose_of_mem_same Q hm, DirectSum.decompose_coe, DirectSum.of_eq_same]
    · rw [DirectSum.decompose_of_mem_ne Q hm h, DirectSum.decompose_coe,
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      simp
  | add m n hm hn => simp [DirectSum.decompose_add, hm, hn]

/-- The homology of a complex of graded modules is the direct sum of its parts of degree `j`, the
classes of the cycles of degree `j`. -/
theorem exists_isInternal_bigradedHomology {C : ℤ → Type} [∀ i, AddCommGroup (C i)]
    [∀ i, Module R (C i)] [∀ i, Module k (C i)] [∀ i, IsScalarTower k R (C i)]
    {d : ∀ i i', C i →ₗ[R] C i'} {P : ∀ i, ℤ → Submodule k (C i)} (h : IsGradedComplex d P)
    (i : ℤ) :
    let K := CochainComplex.of (fun i => ModuleCat.of R (C i))
      (fun i => ModuleCat.ofHom (d i (i + 1))) fun i => ModuleCat.hom_ext (h.1 i)
    ∃ φ : ∀ j, BigradedHomology (fun i i' => (d i i').restrictScalars k) P i j →ₗ[k]
        (ModuleCat.restrictScalars (algebraMap k R)).obj (K.homology i),
      (∀ j, Function.Injective (φ j)) ∧ DirectSum.IsInternal (fun j => LinearMap.range (φ j)) ∧
        ∀ (j : ℤ) (z : ↥(P i j ⊓ LinearMap.ker ((d i (i + 1)).restrictScalars k)))
          (w : K.cycles i), K.iCycles i w = z.1 →
            φ j (Submodule.Quotient.mk z) = K.homologyπ i w := by
  classical
  intro K
  have hd : ∀ a b, a + 1 = b → K.d a b = ModuleCat.ofHom (d a b) := by
    rintro a _ rfl
    exact CochainComplex.of_d (fun i => ModuleCat.of R (C i))
      (fun i => ModuleCat.ofHom (d i (i + 1))) a
  have hi : Function.Injective (K.iCycles i) :=
    (ModuleCat.mono_iff_injective (K.iCycles i)).1 inferInstance
  have hex : (ShortComplex.mk (K.toCycles (i - 1) i) (K.homologyπ i)
      (K.toCycles_comp_homologyπ (i - 1) i)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel (i - 1) i (by simp))
  have hπ : ∀ w : K.cycles i, K.homologyπ i w = 0 → ∃ y, K.toCycles (i - 1) i y = w :=
    (ShortComplex.moduleCat_exact_iff _).1 hex
  let c : ModuleCat.of R (LinearMap.ker (d i (i + 1))) ⟶ K.cycles i :=
    K.liftCycles (ModuleCat.ofHom (Submodule.subtype _)) (i + 1) (by simp) (by
      rw [hd i _ rfl]
      ext x
      exact x.2)
  have hc : ∀ x, K.iCycles i (c x) = x.1 := fun x =>
    ConcreteCategory.congr_hom (K.liftCycles_i _ _ _ _) x
  have hy : ∀ y : C (i - 1), K.iCycles i (K.toCycles (i - 1) i y) = d (i - 1) i y := fun y =>
    (ConcreteCategory.congr_hom (K.toCycles_i (i - 1) i) y).trans (by rw [hd _ _ (by omega)]; rfl)
  let θ : LinearMap.ker (d i (i + 1)) →ₗ[R] K.homology i := (K.homologyπ i).hom ∘ₗ c.hom
  let θk : LinearMap.ker ((d i (i + 1)).restrictScalars k) →ₗ[k]
      (ModuleCat.restrictScalars (algebraMap k R)).obj (K.homology i) :=
    { toFun := fun z => θ ⟨z.1, z.2⟩
      map_add' := fun z z' => map_add θ ⟨z.1, z.2⟩ ⟨z'.1, z'.2⟩
      map_smul' := fun a z => by
        refine Eq.trans (congrArg θ (Subtype.ext ?_)) (map_smul θ (algebraMap k R a) ⟨z.1, z.2⟩)
        exact (algebraMap_smul R a z.1).symm }
  have hθ : ∀ z, θk z = 0 ↔ ∃ y, d (i - 1) i y = z.1 := by
    intro z
    constructor
    · intro hz
      obtain ⟨y, e⟩ := hπ _ hz
      exact ⟨y, (hy y).symm.trans ((congrArg (K.iCycles i) e).trans (hc _))⟩
    · rintro ⟨y, e⟩
      have e' : c ⟨z.1, z.2⟩ = K.toCycles (i - 1) i y :=
        hi ((hc _).trans (e.symm.trans (hy y).symm))
      exact (congrArg (K.homologyπ i) e').trans
        (ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (i - 1) i) y)
  have := fun l => (h.2.2.1 l).chooseDecomposition
  have hs : ∀ a b, a + 1 = b → ∀ (x : C a) (j : ℤ),
      (DirectSum.decompose (P b) (d a b x) j : C b) = d a b (DirectSum.decompose (P a) x j) := by
    rintro a _ rfl x j
    exact decompose_map_of_le ((d a (a + 1)).restrictScalars k) (h.2.1 a) x j
  let φ : ∀ j, BigradedHomology (fun i i' => (d i i').restrictScalars k) P i j →ₗ[k]
      (ModuleCat.restrictScalars (algebraMap k R)).obj (K.homology i) := fun j =>
    Submodule.liftQ _ (θk ∘ₗ Submodule.inclusion inf_le_right) fun x hx => by
      obtain ⟨y, -, e⟩ := hx
      exact (hθ _).2 ⟨y, e⟩
  refine ⟨φ, fun j => ?_, ?_, fun j z w hw => congrArg (K.homologyπ i) (hi ((hc _).trans hw.symm))⟩
  · refine LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ fun x hx => ?_)
    obtain ⟨y, e⟩ := (hθ _).1 hx
    refine ⟨_, (DirectSum.decompose (P (i - 1)) y j).2, ?_⟩
    refine (hs (i - 1) i (by omega) y j).symm.trans ?_
    rw [e]
    exact DirectSum.decompose_of_mem_same _ x.2.1
  · refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun t v hv h0 l hl => ?_
      have hx : ∀ j, j ∈ t → ∃ x : ↥(P i j ⊓ LinearMap.ker ((d i (i + 1)).restrictScalars k)),
          θk (Submodule.inclusion inf_le_right x) = v j := fun j hj => by
        obtain ⟨q, hq⟩ := hv j hj
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact ⟨x, hq⟩
      choose! x hx using hx
      obtain ⟨y, e⟩ := (hθ (∑ j ∈ t, Submodule.inclusion inf_le_right (x j))).1 (by
        rw [map_sum, Finset.sum_congr rfl hx, h0])
      rw [← hx l hl, hθ]
      refine ⟨_, (hs (i - 1) i (by omega) y l).symm.trans ?_⟩
      rw [e, AddSubmonoidClass.coe_finsetSum, DirectSum.decompose_sum, DirectSum.sum_apply,
        AddSubmonoidClass.coe_finsetSum]
      exact (Finset.sum_eq_single l (fun j _ hj => DirectSum.decompose_of_mem_ne _ (x j).2.1 hj)
        fun h => (h hl).elim).trans (DirectSum.decompose_of_mem_same _ (x l).2.1)
    · refine eq_top_iff.2 fun q _ => ?_
      obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance q
      have hw : d i (i + 1) (K.iCycles i w) = 0 := by
        have := ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) w
        rw [hd i _ rfl] at this
        exact this
      have hz : ∀ j, d i (i + 1) (DirectSum.decompose (P i) (K.iCycles i w) j) = 0 := fun j => by
        rw [← hs i _ rfl, hw, DirectSum.decompose_zero]
        rfl
      let z : ∀ j, ↥(P i j ⊓ LinearMap.ker ((d i (i + 1)).restrictScalars k)) := fun j =>
        ⟨_, (DirectSum.decompose (P i) (K.iCycles i w) j).2, hz j⟩
      let t := (DirectSum.decompose (P i) (K.iCycles i w)).support
      have e : θk (∑ j ∈ t, Submodule.inclusion inf_le_right (z j)) = K.homologyπ i w :=
        congrArg (K.homologyπ i) (hi ((hc _).trans ((AddSubmonoidClass.coe_finsetSum _ _).trans
          (DirectSum.sum_support_decompose (P i) (K.iCycles i w)))))
      rw [← e, map_sum]
      exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j
        ⟨Submodule.Quotient.mk (z j), rfl⟩

namespace DrawnDiagram

variable (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k]

/-- **The homology of the complex with its grading.**  The equivariant link homology in the bidegree
`(i, j)` consists of the classes of the cycles of degree `j` in the homology of the complex in
degree `i`, and this homology is the direct sum of these parts. -/
theorem exists_isInternal_foamHomology (i : ℤ) :
    ∃ φ : ∀ j, D.foamHomology N k i j →ₗ[k]
        (ModuleCat.restrictScalars (algebraMap k (SymPoly N k))).obj
          ((D.complex N k).1.homology i),
      (∀ j, Function.Injective (φ j)) ∧ DirectSum.IsInternal (fun j => LinearMap.range (φ j)) ∧
        ∀ (j : ℤ) (z : ↥(D.chainPart N k i j ⊓
            LinearMap.ker ((D.differential N k i (i + 1)).restrictScalars k)))
          (w : (D.complex N k).1.cycles i), (D.complex N k).1.iCycles i w = z.1 →
            φ j (Submodule.Quotient.mk z) = (D.complex N k).1.homologyπ i w :=
  exists_isInternal_bigradedHomology (D.isComplex N k) i

end DrawnDiagram

end GlFoam
