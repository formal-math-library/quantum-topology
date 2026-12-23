/-
Surfaces built by collar-gluings.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Glue
import Canon.Lemmas.FactorizationHomology.Interval
import Canon.Lemmas.Links2.FactorizationHomology.ClopenGluing
import Canon.Lemmas.Topology.BundleOverLine
import Canon.Published2.FinitarySurface
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Surfaces built by collar-gluings

The proofs call a property of surfaces closed under decomposition,
`FactorizationHomology.IsDecompositionClosed`, when it holds on the contractible surfaces and passes
to finite disjoint unions and to collar-gluings, and they call a surface built by collar-gluings,
`FactorizationHomology.IsCollarBuilt`, when it has every such property.  Officially disjoint unions
are not singled out: they are collar-gluings along the empty collar.

## Main results

* `Published2.Links.FactorizationHomology.exists_trivialization`: every collar is a product.
* `Published2.Links.FactorizationHomology.isDecompositionClosed_iff`: for properties that depend on
  the surface up to homeomorphism, the first notion is the official
  `Published2.FinitarySurface.IsClosedUnderCollarGluing`, with the contractible and the empty
  surfaces.
* `Published2.Links.FactorizationHomology.isCollarBuilt_iff`: the second notion is the official
  `Published2.FinitarySurface.IsFinitaryOver`, over the contractible and the empty surfaces.
-/

universe u

open Set Topology TopologicalSpace FactorizationHomology Published2.FinitarySurface

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {s : Bool} {M N : Surface.{u} s} {f : C(M, ℝ)}

/-- A collar-gluing carried along a homeomorphism. -/
private theorem isCollarGluing_comp (hf : M.IsCollarGluing f) (e : N ≃ₜ M) :
    N.IsCollarGluing (f.comp ⟨e, e.continuous⟩) := by
  let e₀ : ((f.comp ⟨e, e.continuous⟩ : C(N, ℝ)) ⁻¹' {(0 : ℝ)}) ≃ₜ (f ⁻¹' {(0 : ℝ)}) :=
    e.subtype fun _ => Iff.rfl
  let e₁ : ((f.comp ⟨e, e.continuous⟩ : C(N, ℝ)) ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ (f ⁻¹' Ioo (-1 : ℝ) 1) :=
    e.subtype fun _ => Iff.rfl
  obtain ⟨h₁, ⟨h₂, h₃, h₄⟩, h₅⟩ := hf
  refine ⟨fun x => h₁ (e x), ⟨e₀.symm.t2Space, e₀.symm.paracompactSpace_iff.1 h₃, fun x => ?_⟩,
    fun t => ?_⟩
  · obtain ⟨k, l, c, hkl, hc⟩ := h₄ (e₀ x)
    exact ⟨k, l, e₀.toOpenPartialHomeomorph.trans c, hkl, by simp [hc]⟩
  · obtain ⟨T, ht⟩ := h₅ t
    exact ⟨(T.compHomeomorph e₁).transFiberHomeomorph e₀.symm, ht⟩

/-- **The collar of a collar-gluing is a product** of its level set over `0` with a line. -/
theorem exists_trivialization (hf : M.IsCollarGluing f) :
    ∃ g : M.collar hf ≃ₜ (f ⁻¹' {(0 : ℝ)}) × ℝ, M.IsCollarTrivialization f g := by
  let ψ : ℝ ≃o Ioo (-1 : ℝ) 1 := orderIsoIooNegOneOne ℝ
  let σ : Ioo (-1 : ℝ) 1 ≃ₜ ℝ := ψ.symm.toHomeomorph
  obtain ⟨φ, hφ⟩ := Bundle.Trivialization.exists_homeomorph_of_forall_exists_mem_baseSet
    (F := f ⁻¹' {(0 : ℝ)}) (proj := σ ∘ (Ioo (-1 : ℝ) 1).restrictPreimage f) fun b => by
      obtain ⟨e, he⟩ := hf.2.2 (σ.symm b)
      exact ⟨e.homeomorphComp σ, he⟩
  refine ⟨φ.trans (Homeomorph.prodComm _ _), ψ, fun x => ?_⟩
  exact ((congrArg (fun t => (ψ t : ℝ)) (hφ x)).trans
    (congrArg Subtype.val (ψ.apply_symm_apply _))).symm

/-- An open interval of the line times a space is a copy of the line times this space. -/
private theorem nonempty_homeomorph_subtype {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    (g : Z ≃ₜ Y × ℝ) {V : Set ℝ} (κ : V ≃ₜ ℝ) : Nonempty ({z // (g z).2 ∈ V} ≃ₜ Z) := by
  let e : {p : Y × ℝ // p.2 ∈ V} ≃ₜ Y × V :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨(g.subtype fun _ => Iff.rfl).trans
    (e.trans (((Homeomorph.refl Y).prodCongr κ).trans g.symm))⟩

/-- The part of a collar-gluing over a basic interval is a copy of one of the two pieces or of the
collar. -/
private theorem exists_homeomorph_preimage (hf : M.IsCollarGluing f) {U : Set ℝ}
    (hU : IntervalOp.IsBasic (Icc (-1 : ℝ) 1) U) :
    ∃ V ∈ ({Iio 1, Ioi (-1), Ioo (-1) 1} : Set (Set ℝ)), Nonempty (f ⁻¹' U ≃ₜ f ⁻¹' V) := by
  obtain ⟨g, ψ, hψ⟩ := exists_trivialization hf
  rcases IntervalOp.isBasic_Icc_iff.1 hU with ⟨a, ha, ha', rfl⟩ | ⟨a, b, ha, hab, hb, rfl⟩ |
    ⟨b, hb, hb', rfl⟩
  · refine ⟨_, .inl rfl, ?_⟩
    obtain ⟨e⟩ := nonempty_homeomorph_sublevel hψ hf.1 ⟨ha, ha'⟩
    exact ⟨(Homeomorph.setCongr (Set.ext fun x => and_iff_right (hf.1 x).1)).trans e⟩
  · refine ⟨_, .inr (.inr rfl), ?_⟩
    have hs : Ioo a b ⊆ Ioo (-1) 1 := Ioo_subset_Ioo ha hb
    obtain ⟨κ⟩ := nonempty_homeomorph_real_of_ordConnected (V := {t | (ψ t : ℝ) ∈ Ioo a b})
      (isOpen_Ioo.preimage (continuous_subtype_val.comp ψ.toHomeomorph.continuous))
      ⟨fun p hp q hq t ht => ⟨lt_of_lt_of_le hp.1 (ψ.monotone ht.1),
        lt_of_le_of_lt (ψ.monotone ht.2) hq.2⟩⟩
      ⟨ψ.symm ⟨(a + b) / 2, hs ⟨by linarith, by linarith⟩⟩, by
        show ((ψ (ψ.symm _) : Ioo (-1 : ℝ) 1) : ℝ) ∈ Ioo a b
        rw [ψ.apply_symm_apply]
        exact ⟨by linarith, by linarith⟩⟩
    obtain ⟨e⟩ := nonempty_homeomorph_subtype g κ
    let e' : {z : f ⁻¹' Ioo (-1 : ℝ) 1 // f z.1 ∈ Ioo a b} ≃ₜ f ⁻¹' Ioo a b :=
      IsEmbedding.subtypeVal.homeomorphOfSubsetRange (s := f ⁻¹' Ioo a b)
        fun x hx => ⟨⟨x, hs hx⟩, rfl⟩
    exact ⟨e'.symm.trans (((Homeomorph.refl (f ⁻¹' Ioo (-1 : ℝ) 1)).subtype fun z =>
      iff_of_eq (congrArg (· ∈ Ioo a b) (hψ z))).trans e)⟩
  · refine ⟨_, .inr (.inl rfl), ?_⟩
    obtain ⟨e⟩ := nonempty_homeomorph_superlevel hψ hf.1 ⟨hb, hb'⟩
    exact ⟨(Homeomorph.setCongr (Set.ext fun x => and_iff_left (hf.1 x).2)).trans e⟩

/-- **Properties closed under decomposition.**  A property of surfaces that depends on the surface
only up to homeomorphism is closed under decomposition just when it holds on the contractible and
the empty surfaces and is officially closed under the formation of collar-gluings. -/
theorem isDecompositionClosed_iff {P : Surface.{u} s → Prop}
    (hP : ∀ M N : Surface.{u} s, Nonempty (M ≃ₜ N) → P M → P N) :
    IsDecompositionClosed P ↔
      (∀ M : Surface.{u} s, ContractibleSpace M ∨ IsEmpty M → P M) ∧
        IsClosedUnderCollarGluing P := by
  constructor
  · intro h
    refine ⟨fun M hM => ?_, fun M f hf h₁ h₂ h₀ => ?_⟩
    · rcases hM with hM | hM
      · exact h.contractible M hM
      · exact h.partition M 0 Fin.elim0 (fun i => i.elim0) (eq_univ_of_forall isEmptyElim)
          fun i => i.elim0
    · obtain ⟨g, hg⟩ := exists_trivialization hf
      refine h.gluing M f hf _ g hg ?_
      rintro ⟨U, n, I, hI, hId, rfl⟩
      refine h.partition _ n (fun i => ⟨{x | f x.1 ∈ I i}, ?_⟩) ?_ ?_ fun i => ?_
      · exact (Surface.isOpen_preimage_of_isDiscLike f hf.1 (hI i).isDiscLike).preimage
          continuous_subtype_val
      · exact fun i j hij => Set.disjoint_left.2 fun x hx hy => Set.disjoint_left.1 (hId hij) hx hy
      · exact eq_univ_of_forall fun x => mem_iUnion.2 (mem_iUnion.1 x.2 :)
      · obtain ⟨V, hV, ⟨e⟩⟩ := exists_homeomorph_preimage hf (hI i)
        have e' : {x : f ⁻¹' ⋃ i, I i // f x.1 ∈ I i} ≃ₜ f ⁻¹' V :=
          (IsEmbedding.subtypeVal.homeomorphOfSubsetRange (s := f ⁻¹' I i)
            fun x hx => ⟨⟨x, mem_iUnion.2 ⟨i, hx⟩⟩, rfl⟩).trans e
        rcases hV with rfl | rfl | rfl
        · exact hP _ _ ⟨e'.symm⟩ h₁
        · exact hP _ _ ⟨e'.symm⟩ h₂
        · exact hP _ _ ⟨e'.symm⟩ h₀
  · rintro ⟨hB, hG⟩
    refine ⟨fun M hM => hB M (.inl hM), fun M n => ?_, fun M f hf Y _ g hg h => ?_⟩
    · induction n generalizing M with
      | zero => exact fun U _ hU _ => hB M (.inr ⟨fun x => by simpa using hU.superset (mem_univ x)⟩)
      | succ n ih =>
        intro U hd hU h
        have h0 : (U 0 : Set M)ᶜ = ⋃ i : Fin n, (U i.succ : Set M) := by
          ext x
          obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.superset (mem_univ x))
          refine ⟨fun hx => ?_, fun hx h0 => ?_⟩
          · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 fun h : i = 0 => hx (h ▸ hi)
            exact mem_iUnion.2 ⟨j, hi⟩
          · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
            exact Set.disjoint_left.1 (hd (Fin.succ_ne_zero j)) hj h0
        have hc : IsClopen (U 0 : Set M) :=
          ⟨isOpen_compl_iff.1 (h0 ▸ isOpen_iUnion fun i => (U i.succ).isOpen), (U 0).isOpen⟩
        obtain ⟨f, hf, h₁, h₂, h₃⟩ := M.exists_isCollarGluing_of_isClopen hc
        let N := M.restrict ⟨_, hc.compl.isOpen⟩
        have hN : P N := by
          refine ih N (fun i => ⟨Subtype.val ⁻¹' (U i.succ : Set M), (U i.succ).isOpen.preimage
            continuous_subtype_val⟩) (fun i j hij => ?_) ?_ fun i => ?_
          · exact (hd ((Fin.succ_injective n).ne hij)).preimage _
          · exact eq_univ_of_forall fun x => mem_iUnion.2 (mem_iUnion.1 (h0.subset x.2) :)
          · refine hP _ _ ⟨(IsEmbedding.subtypeVal.homeomorphOfSubsetRange (s := (U i.succ : Set M))
              fun x hx => ?_).symm⟩ (h i.succ)
            exact ⟨⟨x, h0.superset (mem_iUnion.2 ⟨i, hx⟩)⟩, rfl⟩
        exact hG M f hf (hP _ _ ⟨Homeomorph.setCongr h₁.symm⟩ (h 0))
          (hP N _ ⟨Homeomorph.setCongr h₂.symm⟩ hN) (hB _ (.inr (isEmpty_coe_sort.2 h₃)))
    · have h' {V O : Set ℝ} (hO : IsOpen O) (hV : V = O ∩ Icc (-1) 1)
          (hb : IntervalOp.IsBasic (Icc (-1 : ℝ) 1) V) :
          P (M.restrict ⟨f ⁻¹' O, hO.preimage f.continuous⟩) :=
        hP _ _ ⟨Homeomorph.setCongr (show f ⁻¹' V = f ⁻¹' O by
          rw [hV]
          exact Set.ext fun x => and_iff_left (hf.1 x))⟩ (h ⟨V, hb.isDiscLike⟩)
      refine hG M f hf (h' (V := Ico (-1) 1) isOpen_Iio ?_ ?_)
        (h' (V := Ioc (-1) 1) isOpen_Ioi ?_ ?_) (h' (V := Ioo (-1) 1) isOpen_Ioo ?_ ?_)
      · exact Set.ext fun t => ⟨fun h => ⟨h.2, h.1, h.2.le⟩, fun h => ⟨h.2.1, h.1⟩⟩
      · exact IntervalOp.isBasic_Icc_iff.2 (.inl ⟨1, by norm_num, le_rfl, rfl⟩)
      · exact Set.ext fun t => ⟨fun h => ⟨h.1, h.1.le, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
      · exact IntervalOp.isBasic_Icc_iff.2 (.inr (.inr ⟨-1, le_rfl, by norm_num, rfl⟩))
      · exact (inter_eq_left.2 Ioo_subset_Icc_self).symm
      · exact IntervalOp.isBasic_Icc_iff.2
          (.inr (.inl ⟨-1, 1, le_rfl, by norm_num, le_rfl, rfl⟩))

/-- Finitary surfaces over a class that is invariant under homeomorphisms are a class with the same
property. -/
private theorem isFinitaryOver_congr {B : Surface.{u} s → Prop}
    (hB : ∀ M N : Surface.{u} s, Nonempty (M ≃ₜ N) → B M → B N) (e : M ≃ₜ N)
    (h : IsFinitaryOver B M) : IsFinitaryOver B N := by
  intro P hP hBP
  refine h (fun K => ∀ L : Surface.{u} s, Nonempty (K ≃ₜ L) → P L) (fun K f hf h₁ h₂ h₀ L => ?_)
    (fun K hK L hKL => hBP L (hB K L hKL hK)) N ⟨e⟩
  rintro ⟨e⟩
  exact hP L _ (isCollarGluing_comp hf e.symm) (h₁ _ ⟨e.subtype fun x => by simp⟩)
    (h₂ _ ⟨e.subtype fun x => by simp⟩) (h₀ _ ⟨e.subtype fun x => by simp⟩)

/-- **Surfaces built by collar-gluings.**  A surface is built by collar-gluings in the sense of the
proofs just when it is officially finitary over the contractible and the empty surfaces. -/
theorem isCollarBuilt_iff (M : Surface.{u} s) :
    IsCollarBuilt.{u} s M ↔ IsFinitaryOver (fun N => ContractibleSpace N ∨ IsEmpty N) M := by
  have hB (M N : Surface.{u} s) : Nonempty (M ≃ₜ N) →
      ContractibleSpace M ∨ IsEmpty M → ContractibleSpace N ∨ IsEmpty N := fun ⟨e⟩ =>
    Or.imp (fun _ => e.symm.contractibleSpace) fun _ => e.symm.isEmpty
  constructor
  · intro h
    refine h (IsFinitaryOver _) ((isDecompositionClosed_iff fun M N ⟨e⟩ h =>
      isFinitaryOver_congr hB e h).2 ⟨fun M hM P _ hBP => hBP M hM, ?_⟩) M ⟨.refl _⟩
    exact fun M f hf h₁ h₂ h₀ P hP hBP =>
      hP M f hf (h₁ P hP hBP) (h₂ P hP hBP) (h₀ P hP hBP)
  · intro h
    refine h (fun N => IsCollarBuilt.{u} s N) (fun M f hf h₁ h₂ h₀ => ?_) fun N hN => ?_
    · obtain ⟨g, ψ, hψ⟩ := exists_trivialization hf
      exact .of_gluing f hf.1 hf.2.1 g ψ hψ h₁ h₂ (h₀.congr g)
    · rcases hN with hN | hN
      · exact .of_contractible
      · exact .of_partition (ι := Fin 0) Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
          (eq_univ_of_forall isEmptyElim) fun i => i.elim0

end Published2.Links.FactorizationHomology
