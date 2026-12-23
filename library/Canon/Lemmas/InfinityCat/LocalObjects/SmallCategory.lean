import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LocalObjects.Star
import Canon.Lemmas.InfinityCat.SmallClosure
import Canon.Lemmas.InfinityCat.SmallModel
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# A small filtered category of local equivalences

Let `C` be a cocomplete quasicategory with small fillers up to homotopy, `S` a small set of its
edges and `x` an object.  For every regular cardinal `κ` there is a small `κ`-filtered simplicial
subset `J` of the objects under `x`, consisting of local equivalences and closed under the
contraction onto the degenerate edge, in which every extension problem at a vertex is solved
along some edge out of that vertex: it is closed off under cocones, solutions, inner horns and
the contraction.

## Main results

* `InfinityCat.exists_filtered_localEquiv`: the simplicial subset.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- An extension problem for the edge `s` at the object `y`. -/
def Problem (s : C _⦋1⦌) (n : ℕ) (y : C _⦋0⦌) : Type u :=
  {c : (prismRim n : SSet.{u}) ⊗ Δ[1] ⟶ C //
    ι₁ ≫ c = SSet.const y ∧ ι₀ ≫ c = (prismRim n).ι ≫ snd _ _ ≫ SSet.yonedaEquiv.symm s}

/-- A small set of extension problems meets every class under homotopy relative to the ends. -/
theorem exists_small_problems [Quasicategory C] (hfill : HasSmallFillers.{w} C) (s : C _⦋1⦌)
    (n : ℕ) (y : C _⦋0⦌) :
    ∃ R : Set (Problem s n y), Small.{w} R ∧ ∀ c : Problem s n y, ∃ r ∈ R,
      RelHomotopic ((⊥ : (prismRim n : SSet.{u}).Subcomplex).unionProd
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)) c.1 r.1 := by
  let A := (⊥ : (prismRim n : SSet.{u}).Subcomplex).unionProd
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  by_cases h : Nonempty (Problem s n y)
  · obtain ⟨c₀⟩ := h
    have : SSet.Finite ((prismRim n : SSet.{u}) ⊗ Δ[1]) := inferInstance
    obtain ⟨R, hR, hRA, hRcov⟩ := hfill.hasSmallExtensions A
      (fun b => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ])))
      (A.ι ≫ c₀.1)
    have hA : ∀ c : Problem s n y, A.ι ≫ c.1 = A.ι ≫ c₀.1 := fun c => by
      ext d ⟨⟨q, t⟩, hq⟩
      obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary
        (((Subcomplex.mem_unionProd_iff _ _ _).1 hq).resolve_right fun h => h.elim)
      dsimp only at hi
      subst hi
      fin_cases i
      · exact (congrArg (fun φ : (prismRim n : SSet.{u}) ⟶ C => φ.app d q) c.2.2).trans
          (congrArg (fun φ : (prismRim n : SSet.{u}) ⟶ C => φ.app d q) c₀.2.2).symm
      · exact (congrArg (fun φ : (prismRim n : SSet.{u}) ⟶ C => φ.app d q) c.2.1).trans
          (congrArg (fun φ : (prismRim n : SSet.{u}) ⟶ C => φ.app d q) c₀.2.1).symm
    have hends : ∀ r ∈ R, ι₁ ≫ r = SSet.const y ∧
        ι₀ ≫ r = (prismRim n).ι ≫ snd _ _ ≫ SSet.yonedaEquiv.symm s := fun r hr => by
      have key : ∀ d (q : (prismRim n : SSet.{u}).obj d) (i : Fin 2),
          r.app d (q, endSimplex d i) = c₀.1.app d (q, endSimplex d i) := fun d q i =>
        congrArg (fun φ : (A : SSet.{u}) ⟶ C => φ.app d ⟨(q, endSimplex d i),
          (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map
            _ (by simp [boundary_obj_eq_univ])))⟩) (hRA r hr)
      constructor
      · rw [← c₀.2.1]
        ext d q
        exact key d q 1
      · rw [← c₀.2.2]
        ext d q
        exact key d q 0
    refine ⟨Set.range fun r : R => (⟨r.1, hends r.1 r.2⟩ : Problem s n y), small_range _,
      fun c => ?_⟩
    obtain ⟨r, hr, hcr⟩ := hRcov c.1 (hA c)
    exact ⟨_, ⟨⟨r, hr⟩, rfl⟩, hcr⟩
  · exact ⟨∅, inferInstance, fun c => (h ⟨c⟩).elim⟩

/-- A small `κ`-filtered simplicial subset of local equivalences out of `x`, closed under the
contraction, in which all extension problems are solved. -/
theorem exists_filtered_localEquiv [Quasicategory C] {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hC : ∀ U : SSet.{u}, (∀ d, Small.{w} (U.obj d)) → HasColimitsOfShape U C)
    (hfill : HasSmallFillers.{w} C) (S : Set (C _⦋1⦌)) [Small.{w} S] (x : C _⦋0⦌)
    (φ : altSliceUnder x ⊗ Δ[1] ⟶ altSliceUnder x) (hφ₀ : ι₀ ≫ φ = SSet.const (altSliceUnder.id x))
    (hφ₁ : ι₁ ≫ φ = 𝟙 _) :
    ∃ J : (altSliceUnder x).Subcomplex, (∀ d, Small.{w} (J.obj d)) ∧
      SSet.IsCardinalFiltered.{w} κ (J : SSet.{u}) ∧
      (∀ v ∈ J.obj (op ⦋0⦌), IsLocalEquiv.{w} S (altSliceUnder.edge v)) ∧
      altSliceUnder.id x ∈ J.obj (op ⦋0⦌) ∧ Subcomplex.range (J.ι ▷ Δ[1] ≫ φ) ≤ J ∧
      ∀ (v : (J : SSet.{u}) _⦋0⦌), ∀ s ∈ S, ∀ (n : ℕ)
        (c : Problem s n ((altSlice.forget _).app _ v.1)),
        ∃ ε : Δ[1] ⟶ (J : SSet.{u}), ε.app _ (stdSimplex.obj₀Equiv.symm 0) = v ∧
          SolvesProblem (prismRim n) (snd _ _ ≫ SSet.yonedaEquiv.symm s) c.1 c.2.1
            (ε ≫ J.ι ≫ altSlice.forget _) := by
  classical
  let D : SSet.{u} := altSliceUnder x
  let P : Set (D _⦋0⦌) := {v | IsLocalEquiv.{w} S (altSliceUnder.edge v)}
  let F := fullSubcomplex D P
  have hmem : ∀ v, v ∈ F.obj (op ⦋0⦌) ↔ v ∈ P := vertex_mem_fullSubcomplex_iff
  have hid : altSliceUnder.id x ∈ P := by
    change IsLocalEquiv.{w} S _
    rw [altSliceUnder.edge_id]
    exact isLocalEquiv_const S x
  have hvtx : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌, ∃ i, t = endSimplex (op ⦋0⦌) i := fun t =>
    ⟨stdSimplex.obj₀Equiv t, stdSimplex.obj₀Equiv.injective rfl⟩
  have hcyl : ∀ {B : SSet.{u}} (L : B ⊗ Δ[1] ⟶ D), (∀ b, (ι₀ ≫ L).app _ b ∈ P) →
      (∀ b, (ι₁ ≫ L).app _ b ∈ P) → Subcomplex.range L ≤ F := fun {B} L h₀ h₁ =>
    range_le_fullSubcomplex L fun q => by
      obtain ⟨b, t⟩ := q
      obtain ⟨i, rfl⟩ := hvtx t
      fin_cases i
      exacts [h₀ b, h₁ b]
  -- cocones
  have hcocone : ∀ B : D.Subcomplex, ∃ L : (B : SSet.{u}) ⊗ Δ[1] ⟶ D, B ≤ F →
      HasCardinalLT (Σ n, (B : SSet.{u}).nonDegenerate n) κ →
        ι₀ ≫ L = B.ι ∧ ∃ v, ι₁ ≫ L = SSet.const v ∧ Subcomplex.range L ≤ F := fun B => by
    by_cases h : B ≤ F ∧ HasCardinalLT (Σ n, (B : SSet.{u}).nonDegenerate n) κ
    · obtain ⟨v, L, hv, hL₀, hL₁⟩ := exists_cocone_altSliceUnder hC
        (fun d => small_obj_of_hasCardinalLT h.2 d) B.ι
        fun b => (hmem _).1 (h.1 _ b.2)
      refine ⟨L, fun _ _ => ⟨hL₀, v, hL₁, hcyl L (fun b => ?_) fun b => ?_⟩⟩
      · rw [hL₀]
        exact (hmem _).1 (h.1 _ b.2)
      · rw [hL₁, const_app_vertex]
        exact hv
    · exact ⟨fst _ _ ≫ B.ι, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
  choose L hL using hcocone
  -- fillers
  have hhorn : ∀ (n : ℕ) (i : Fin (n + 3)) (σ : (Λ[n + 2, i] : SSet.{u}) ⟶ D),
      ∃ τ : Δ[n + 2] ⟶ D, 0 < i → i < Fin.last (n + 2) →
        (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ τ = σ := fun n i σ => by
    by_cases h : 0 < i ∧ i < Fin.last (n + 2)
    · obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h.1 h.2 σ
      exact ⟨τ, fun _ _ => hτ.symm⟩
    · exact ⟨SSet.const (altSliceUnder.id x), fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
  choose τ hτ using hhorn
  -- solutions
  have hreps := fun (s : C _⦋1⦌) (n : ℕ) (y : C _⦋0⦌) => exists_small_problems hfill s n y
  choose R hR hRcov using hreps
  have hsolve : ∀ (v : D _⦋0⦌) (s : S) (n : ℕ) (c : Problem s.1 n ((altSlice.forget _).app _ v)),
      ∃ ε : Δ[1] ⟶ D, v ∈ P → ε.app _ (stdSimplex.obj₀Equiv.symm 0) = v ∧
        Subcomplex.range ε ≤ F ∧ SolvesProblem (prismRim n) (snd _ _ ≫ SSet.yonedaEquiv.symm s.1)
          c.1 c.2.1 (ε ≫ altSlice.forget _) := fun v s n c => by
    by_cases h : v ∈ P
    · obtain ⟨e, he₀, he, hec⟩ := exists_localEquiv_solvesProblem hC s.2 n c.1 c.2.1 c.2.2
      obtain ⟨ε, hε₀, hεe, hε₁⟩ := exists_edge_altSliceUnder v h e he he₀
      refine ⟨ε, fun _ => ⟨hε₀, range_le_fullSubcomplex ε fun j => ?_, by rwa [hεe]⟩⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
      fin_cases i
      · exact (congrArg (· ∈ P) hε₀).mpr h
      · exact hε₁
    · exact ⟨SSet.const v, fun h' => (h h').elim⟩
  choose E hE using hsolve
  -- the operation
  let Horn (B : D.Subcomplex) :=
    Σ n : ℕ, Σ i : Fin (n + 3), (Λ[n + 2, i] : SSet.{u}) ⟶ (B : SSet.{u})
  let Sol (B : D.Subcomplex) := Σ v : (B : SSet.{u}) _⦋0⦌, Σ s : S, Σ n : ℕ,
    R s.1 n ((altSlice.forget _).app _ v.1)
  let Φ : D.Subcomplex → D.Subcomplex := fun B =>
    Subcomplex.range (L B) ⊔ Subcomplex.range (B.ι ▷ Δ[1] ≫ φ) ⊔
      (⨆ p : Horn B, Subcomplex.range (τ p.1 p.2.1 (p.2.2 ≫ B.ι))) ⊔
      ⨆ p : Sol B, Subcomplex.range (E p.1.1 p.2.1 p.2.2.1 p.2.2.2.1)
  have hrange : ∀ {Y : SSet.{u}} (f : Y ⟶ D), (∀ d, Small.{w} (Y.obj d)) →
      ∀ d, Small.{w} ((Subcomplex.range f).obj d) := fun {Y} f hY d => by
    have := hY d
    exact small_range _
  have hΦ : ∀ B : D.Subcomplex, HasCardinalLT (Σ n, (B : SSet.{u}).nonDegenerate n) κ →
      ∀ d, Small.{w} ((Φ B).obj d) := fun B hB d => by
    have hBs := small_obj_of_hasCardinalLT hB
    have : Small.{w} (Horn B) := by
      have h1 : ∀ n (i : Fin (n + 3)),
          Small.{w} ((Λ[n + 2, i] : SSet.{u}) ⟶ (B : SSet.{u})) :=
        fun n i => small_hom_of_finite hBs
      infer_instance
    have : Small.{w} ((B : SSet.{u}) _⦋0⦌) := hBs _
    have : Small.{w} (Sol B) := by
      have := fun (v : (B : SSet.{u}) _⦋0⦌) (s : S) (n : ℕ) =>
        hR s.1 n ((altSlice.forget _).app _ v.1)
      infer_instance
    have hsup : ∀ A A' : D.Subcomplex, Small.{w} (A.obj d) → Small.{w} (A'.obj d) →
        Small.{w} ((A ⊔ A').obj d) := fun A A' _ _ => small_union _ _
    exact hsup _ _ (hsup _ _ (hsup _ _ (hrange (L B) (small_obj_tensor hBs (small_obj_stdSimplex 1)) d)
      (hrange _ (small_obj_tensor hBs (small_obj_stdSimplex 1)) d))
      (small_iSup_obj.{w} (fun p : Horn B => Subcomplex.range (τ p.1 p.2.1 (p.2.2 ≫ B.ι)))
        (fun p => hrange _ (small_obj_stdSimplex _)) d))
      (small_iSup_obj.{w} (fun p : Sol B =>
        Subcomplex.range (E p.1.1 p.2.1 p.2.2.1 p.2.2.2.1))
        (fun p => hrange _ (small_obj_stdSimplex _)) d)
  let J₀ := Subcomplex.ofSimplex (altSliceUnder.id x)
  obtain ⟨J₁, hJ₀, hJs, hJ⟩ := exists_closed_of_hasCardinalLT hκ J₀
    (fun d => small_ofSimplex_obj _ d) Φ hΦ
  let J := J₁ ⊓ F
  have hJF : J ≤ F := inf_le_right
  have hclosed : ∀ B, B ≤ J → HasCardinalLT (Σ n, (B : SSet.{u}).nonDegenerate n) κ → Φ B ≤ J₁ :=
    fun B hB hBκ => hJ B (hB.trans inf_le_left) hBκ
  have hone : ∀ {k : ℕ} (b : D _⦋k⦌),
      HasCardinalLT (Σ n, (Subcomplex.ofSimplex b : SSet.{u}).nonDegenerate n) κ := fun b => by
    have e := Subcomplex.range_eq_ofSimplex (SSet.yonedaEquiv.symm b)
    rw [Equiv.apply_symm_apply] at e
    rw [← e]
    exact hasCardinalLT_nonDegenerate_range _ (hasCardinalLT_nonDegenerate_of_finite hκ)
  have hφP : ∀ b : D _⦋0⦌, b ∈ P → ∀ t, φ.app _ (b, t) ∈ P := fun b hb t => by
    obtain ⟨i, rfl⟩ := hvtx t
    fin_cases i
    · exact (congrArg (· ∈ P) ((congrArg (fun ψ : D ⟶ D => ψ.app _ b) hφ₀).trans
        (const_app_vertex _ b))).mpr hid
    · exact (congrArg (· ∈ P) (congrArg (fun ψ : D ⟶ D => ψ.app _ b) hφ₁)).mpr hb
  refine ⟨J, fun d => ?_, ⟨⟨fun n i σ h0 hn => ?_⟩, fun A p hA => ?_⟩,
    fun v hv => (hmem v).1 hv.2, ⟨hJ₀ _ (Subcomplex.mem_ofSimplex_obj _), (hmem _).2 hid⟩,
    ?_, fun v s hs n c => ?_⟩
  · have := hJs d
    exact small_subset (Set.inter_subset_left (s := J₁.obj d) (t := F.obj d))
  · let B := Subcomplex.range (σ ≫ J.ι)
    have hB : B ≤ J := by
      rintro d _ ⟨q, rfl⟩
      exact (σ.app d q).2
    have h := hclosed B hB
      (hasCardinalLT_nonDegenerate_range _ (hasCardinalLT_nonDegenerate_of_finite hκ))
    let σ' := Subcomplex.toRange (σ ≫ J.ι)
    have hfill' := hτ n i (σ' ≫ B.ι) h0 hn
    have hle : Subcomplex.range (τ n i (σ' ≫ B.ι)) ≤ J := by
      refine le_inf (le_trans ?_ h) (range_le_fullSubcomplex _ fun j => ?_)
      · exact le_trans (le_iSup (fun p : Horn B => Subcomplex.range (τ p.1 p.2.1 (p.2.2 ≫ B.ι)))
          ⟨n, i, σ'⟩) (le_trans le_sup_right le_sup_left)
      · have hv : j ∈ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
          rw [horn_obj_eq_univ _ _ (by omega)]
          trivial
        have e := congrArg (fun ψ : (Λ[n + 2, i] : SSet.{u}) ⟶ D => ψ.app _ ⟨j, hv⟩) hfill'
        refine (congrArg (· ∈ P) e).mpr ?_
        exact (hmem _).1 (hJF _ (σ.app _ ⟨j, hv⟩).2)
    refine ⟨Subcomplex.lift _ hle, ?_⟩
    rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, hfill', Subcomplex.toRange_ι]
  · let B := Subcomplex.range (p ≫ J.ι)
    have hB : B ≤ J := by
      rintro d _ ⟨q, rfl⟩
      exact (p.app d q).2
    have hBκ := hasCardinalLT_nonDegenerate_range (p ≫ J.ι) hA
    obtain ⟨hL₀, v, hL₁, hLF⟩ := hL B (hB.trans hJF) hBκ
    have hle : Subcomplex.range (Subcomplex.toRange (p ≫ J.ι) ▷ Δ[1] ≫ L B) ≤ J :=
      (show _ ≤ Subcomplex.range (L B) by rintro d _ ⟨q, rfl⟩; exact ⟨_, rfl⟩).trans (le_inf (le_trans (le_trans (le_trans le_sup_left
        le_sup_left) le_sup_left) (hclosed B hB hBκ)) hLF)
    let h : A ⊗ Δ[1] ⟶ (J : SSet.{u}) := Subcomplex.lift _ hle
    by_cases hne : ∃ a : A _⦋0⦌, True
    · obtain ⟨a, -⟩ := hne
      have hv : v ∈ J.obj (op ⦋0⦌) := by
        have e := congrArg (fun ψ : A ⟶ D => ψ.app _ a)
          (show ι₁ ≫ h ≫ J.ι = SSet.const v by
            rw [Subcomplex.lift_ι, ι₁_comp_assoc, hL₁, comp_const])
        exact (const_app_vertex v a) ▸ e ▸ (h.app _ ((ι₁ : A ⟶ _).app _ a)).2
      obtain ⟨c, -⟩ := exists_coconeCylinder_eq (p := p) h (⟨v, hv⟩ : (J : SSet.{u}) _⦋0⦌)
        (by rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc, hL₀,
          Subcomplex.toRange_ι])
        (by rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc, hL₁,
          comp_const]; rfl)
      exact ⟨c⟩
    · have hemp : ∀ d, IsEmpty (A.obj d) := fun d => ⟨fun a => hne
        ⟨A.map (SimplexCategory.const ⦋0⦌ d.unop 0).op a, trivial⟩⟩
      let k₀ : (J : SSet.{u}) _⦋0⦌ :=
        ⟨altSliceUnder.id x, hJ₀ _ (Subcomplex.mem_ofSimplex_obj _), (hmem _).2 hid⟩
      obtain ⟨c, -⟩ := exists_coconeCylinder_eq (p := p) h k₀
        (by ext d a; exact (hemp d).elim a) (by ext d a; exact (hemp d).elim a)
      exact ⟨c⟩
  · rintro d _ ⟨⟨⟨b, hb⟩, t⟩, rfl⟩
    obtain ⟨⟨m⟩⟩ := d
    refine ⟨?_, fun e => ?_⟩
    · have h := hclosed (Subcomplex.ofSimplex b) ((Subcomplex.ofSimplex_le_iff _ _).2 hb) (hone b)
      exact h _ (Or.inl (Or.inl (Or.inr ⟨(⟨b, Subcomplex.mem_ofSimplex_obj b⟩, t), rfl⟩)))
    · let q : (D ⊗ Δ[1] : SSet.{u}).obj (op ⦋m⦌) := (b, t)
      have h : φ.app (op ⦋0⦌) ((D ⊗ Δ[1] : SSet.{u}).map e.op q) =
          D.map e.op (φ.app (op ⦋m⦌) q) := NatTrans.naturality_apply φ e.op q
      exact (congrArg (· ∈ P) h).mp (hφP _ (hb.2 e) _)
  · obtain ⟨r, hr, hcr⟩ := hRcov s n _ c
    obtain ⟨hE₀, hEF, hsol⟩ := hE v.1 ⟨s, hs⟩ n r ((hmem _).1 v.2.2)
    let B := Subcomplex.ofSimplex v.1
    have h := hclosed B ((Subcomplex.ofSimplex_le_iff _ _).2 v.2) (hone v.1)
    have hle : Subcomplex.range (E v.1 ⟨s, hs⟩ n r) ≤ J :=
      le_inf (le_trans (le_trans (le_iSup (fun p : Sol B =>
        Subcomplex.range (E p.1.1 p.2.1 p.2.2.1 p.2.2.2.1))
        ⟨⟨v.1, Subcomplex.mem_ofSimplex_obj v.1⟩, ⟨s, hs⟩, n, r, hr⟩) le_sup_right) h) hEF
    refine ⟨Subcomplex.lift _ hle, Subtype.ext hE₀, ?_⟩
    have e : Subcomplex.lift _ hle ≫ J.ι ≫ altSlice.forget _ =
        E v.1 ⟨s, hs⟩ n r ≫ altSlice.forget _ := Subcomplex.lift_ι_assoc _ _ _
    rw [e]
    exact hsol.of_relHomotopic hcr

end InfinityCat
