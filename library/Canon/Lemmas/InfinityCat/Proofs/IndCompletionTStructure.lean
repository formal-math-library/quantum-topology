import Canon.InfinityCat.IndCompletionPredicate
import Canon.InfinityFoundations.StableHomotopyCategory
import Canon.Lemmas.CategoryTheory.Triangulated.CoherentRepresentatives
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.CompactTriangulated
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.IndCompletionDetection
import Canon.Lemmas.InfinityCat.PresentableTensor.Universal
import Canon.Lemmas.InfinityCat.Proofs.CoherentCompletion
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# The t-structure on an Ind-completion of coherent objects

Let `S` be a set of objects of a stable quasicategory `D` with a t-structure, let `j` exhibit a
stable quasicategory `C` as the Ind-completion of the full subcategory on `S`, with `S` giving all
compact objects, and let `Ψ : C ⟶ D` preserve small colimits and extend the inclusion of `S`.
If `S` is small up to isomorphism, bounded and closed under truncation, maps out of its heart are
tested on finitely many elements of the homological functors detecting the t-structure, and the
elements of bounded below objects come from `S`, then `Ψ` pulls the t-structure back to one with
coconnective part closed under filtered colimits, is t-exact and is an equivalence in degrees
at least `n`; it is an equivalence when the objects of `S` are compact and detect zero objects,
and only if they are, up to isomorphism, exactly the compact objects. The example is
`IndCoh ⟶ QCoh` on a quasi-compact separated derived scheme almost of finite type
(Gaitsgory–Rozenblyum, I.4, 1.2).

## Main results

* `InfinityCat.isZero_of_compact_homs`: compact objects detect zero objects in an Ind-completion.
* `InfinityCat.indCompletion_tStructure`: the theorem.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityFoundations

noncomputable section

namespace InfinityCat

/-- In an Ind-completion with small colimits, an object to which there are no morphisms from the
compact objects but the zero ones is zero in the homotopy category. -/
theorem isZero_of_compact_homs {A C : SSet.{u}} [Quasicategory C] [UnivLE.{w, u}]
    [Preadditive (hoFunctor.obj C)] {j : A ⟶ C} (hj : IsIndCompletion.{w} j)
    (hcC : SSet.IsCocomplete.{w} C) {z : C _⦋0⦌} (hz : IsZeroVertex C z)
    (hzc : SSet.IsCardinalCompact.{w} Cardinal.aleph0 z) {u : C _⦋0⦌}
    (h : ∀ x, SSet.IsCardinalCompact.{w} Cardinal.aleph0 x →
      ∀ f : hoObj x ⟶ hoObj u, f = 0) : IsZero (hoObj u) := by
  obtain ⟨_, _, -, -, hcpt, -⟩ := id hj
  let P : Set (C _⦋0⦌) := {x | SSet.IsCardinalCompact.{w} Cardinal.aleph0 x}
  let W : SSet.{u} := fullSubcomplex C P
  let i : W ⟶ C := (fullSubcomplex C P).ι
  have : Quasicategory W := quasicategory_fullSubcomplex P
  have hshape : ∀ n : ℕ, HasColimitsOfShape (∂Δ[n + 1] : SSet.{u}) C := fun n =>
    hasColimitsOfShape_of_isCocomplete hcC fun _ => inferInstance
  have hfin : ∀ n : ℕ, HasCardinalLT
      (Σ m, (∂Δ[n + 1] : SSet.{u}).nonDegenerate m) Cardinal.aleph0.{w} := fun n => by
    rw [hasCardinalLT_aleph0_iff]
    exact _root_.Finite.of_injective (fun p => SSet.N.mk p.2.1 p.2.2) fun ⟨m, x⟩ ⟨l, y⟩ hxy => by
      obtain rfl : m = l := congrArg (fun t : (∂Δ[n + 1] : SSet.{u}).N => t.dim) hxy
      rw [SSet.N.ext_iff, SSet.S.ext_iff'] at hxy
      aesop
  have hclosed : ∀ (n : ℕ) (c : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌),
      IsColimitCocone c x → (∀ k, (ι₀ ≫ c).app _ k ∈ P) → x ∈ P := fun n c x hc hk =>
    hc.isCardinalCompact Cardinal.isRegular_aleph0 (hfin n) hk
  have hW : ∀ n : ℕ, HasColimitsOfShape (∂Δ[n + 1] : SSet.{u}) W := fun n =>
    hasColimitsOfShape_fullSubcomplex (hshape n) (hclosed n)
  have hi : ∀ n : ℕ, PreservesColimitsOfShape (∂Δ[n + 1] : SSet.{u}) i := fun n => by
    refine preservesColimitsOfShape_of_exists i fun d => ?_
    obtain ⟨c, y, hc₀, hc⟩ := hshape n (d ≫ i)
    have hd : ∀ k, (ι₀ ≫ c).app _ k ∈ P := fun k => hc₀ ▸
      (vertex_mem_fullSubcomplex_iff _).1 (d.app _ k).2
    have hy : y ∈ P := hclosed n c y hc hd
    have hcP : ∀ t : ((∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋0⦌, c.app _ t ∈ P := by
      rintro ⟨k, t⟩
      obtain ⟨l, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      fin_cases l
      · exact hd k
      · exact ((congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C => φ.app (op ⦋0⦌) k) hc.1).trans
          (SSet.const_app_vertex _ _)).symm ▸ hy
    refine ⟨Subcomplex.lift c (range_le_fullSubcomplex c hcP),
      ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩, ?_,
      isColimitCocone_of_comp_fullSubcomplex_ι _ _ hc, hc⟩
    rw [← cancel_mono (fullSubcomplex C P).ι, Category.assoc, Subcomplex.lift_ι, hc₀]
  let z' : W _⦋0⦌ := ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hzc⟩
  have hz' : IsStronglyFinal z' := fun n σ hσ => by
    obtain ⟨τ, hτ⟩ := (isStronglyFinal_iff_isHomTerminal z).2 hz.2 n (σ ≫ i)
      ((congrArg (i.app _) hσ).trans rfl)
    have hτP : ∀ y : (Δ[n + 1] : SSet.{u}) _⦋0⦌, τ.app _ y ∈ P := fun y => by
      have hy : y ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := by
        rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
        trivial
      exact (congrArg (fun t : (∂Δ[n + 1] : SSet.{u}) ⟶ C => t.app _ ⟨y, hy⟩ ∈ P) hτ).mpr
        ((vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨y, hy⟩).2)
    exact ⟨Subcomplex.lift τ (range_le_fullSubcomplex τ hτP),
      by rw [← cancel_mono i]; exact hτ⟩
  have hu : IsStronglyFinal u := hj.isStronglyFinal_of_values fun a m s hs => by
    obtain ⟨ε, -⟩ := TwoCells.exists_homMk_eq (E := C) (x := z) (y := u) (0 : hoObj z ⟶ hoObj u)
    exact exists_filler_of_homMk i hW hi hz' ε
      (fun x δ => ⟨(hz'.nonempty_edge x).some,
        (h _ ((vertex_mem_fullSubcomplex_iff _).1 x.2) _).trans
          (h _ ((vertex_mem_fullSubcomplex_iff _).1 x.2) _).symm⟩)
      ⟨j.app _ a, (vertex_mem_fullSubcomplex_iff _).2 (hcpt a)⟩ s hs
  rw [IsZero.iff_id_eq_zero]
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := C) (x := u) (y := u) (0 : hoObj u ⟶ hoObj u)
  obtain ⟨t⟩ := hu.nonempty_compStruct (Edge.id u) e (Edge.id u)
  have hid : Truncated.HomotopyCategory.homMk (Edge.id u).toTruncated = 𝟙 (hoObj u) :=
    Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj C) u
  exact (hid.symm.trans ((Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated).symm.trans
    ((congrArg (· ≫ _) hid).trans (Category.id_comp _)))).trans he

/-- Along an extension of a full inclusion, morphisms between values of a full functor are
mapped bijectively. -/
theorem bijective_map_of_natEquiv {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {S : Set (D _⦋0⦌)} {j : (fullSubcomplex D S : SSet.{u}) ⟶ C} {F : C ⟶ D}
    (hj : SSet.Quasicategory.IsFullyFaithful j)
    (hψ : SSet.NatEquiv (j ≫ F) (fullSubcomplex D S).ι) :
    ∃ _ : ∀ a : (fullSubcomplex D S : SSet.{u}) _⦋0⦌,
        (hoFunctor.map F).toFunctor.obj (hoObj (j.app _ a)) ≅ hoObj a.1, ∀ a b,
      Function.Bijective ((hoFunctor.map F).toFunctor.map :
        (hoObj (j.app _ a) ⟶ hoObj (j.app _ b)) → _) := by
  have : Quasicategory (fullSubcomplex D S : SSet.{u}) := quasicategory_fullSubcomplex S
  obtain ⟨h, h₀, h₁, hh⟩ :=
    CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv hψ
  have hinv := (MapEdge.isInvertibleTransformation_iff h h₀ h₁).1 hh
  let c : ∀ a : (fullSubcomplex D S : SSet.{u}) _⦋0⦌,
      (hoFunctor.map F).toFunctor.obj (hoObj (j.app _ a)) ≅ hoObj a.1 :=
    fun a => @asIso _ _ _ _ _ (hinv a)
  let I := Truncated.mapHomotopyCategory ((truncation 2).map (fullSubcomplex D S).ι)
  have : I.Full := full_mapHomotopyCategory_ι S
  have : I.Faithful := faithful_mapHomotopyCategory_ι S
  refine ⟨c, fun a b => ⟨fun g g' hg => ?_, fun f => ?_⟩⟩
  · obtain ⟨d, rfl⟩ := TwoCells.exists_homMk_eq g
    obtain ⟨d', rfl⟩ := TwoCells.exists_homMk_eq g'
    obtain ⟨e, he⟩ := exists_homMk_map_eq_of_isFullyFaithful hj d
    obtain ⟨e', he'⟩ := exists_homMk_map_eq_of_isFullyFaithful hj d'
    rw [← he, ← he'] at hg ⊢
    have h₂ : I.map (Truncated.HomotopyCategory.homMk e.toTruncated) =
        I.map (Truncated.HomotopyCategory.homMk e'.toTruncated) :=
      (cancel_epi (c a).hom).1 ((homMk_component_square h h₀ h₁ e).trans
        ((congrArg (· ≫ (c b).hom) hg).trans (homMk_component_square h h₀ h₁ e').symm))
    exact congrArg (Truncated.mapHomotopyCategory ((truncation 2).map j)).map
      (I.map_injective h₂)
  · obtain ⟨e, he⟩ := (full_mapHomotopyCategory_ι S).map_surjective
      (X := Truncated.HomotopyCategory.mk a) (Y := Truncated.HomotopyCategory.mk b)
      ((c a).inv ≫ f ≫ (c b).hom)
    obtain ⟨d, rfl⟩ := TwoCells.exists_homMk_eq e
    refine ⟨Truncated.HomotopyCategory.homMk (d.map j).toTruncated, ?_⟩
    rw [← cancel_mono (c b).hom]
    exact (homMk_component_square h h₀ h₁ d).symm.trans
      ((congrArg ((c a).hom ≫ ·) he).trans ((c a).hom_inv_id_assoc _))

variable {C D : SSet.QCat.{u}} [UnivLE.{w, u}]
  [HasShift (hoFunctor.obj C.obj) ℤ]
  [Preadditive (hoFunctor.obj C.obj)]
  [HasZeroObject (hoFunctor.obj C.obj)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C.obj) n).Additive]
  [Pretriangulated (hoFunctor.obj C.obj)]
  [CategoryTheory.IsTriangulated (hoFunctor.obj C.obj)]
  [LocallySmall.{w} (hoFunctor.obj C.obj)]
  [HasCoproducts.{w} (hoFunctor.obj C.obj)]
  [HasShift (hoFunctor.obj D.obj) ℤ]
  [Preadditive (hoFunctor.obj D.obj)]
  [HasZeroObject (hoFunctor.obj D.obj)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj D.obj) n).Additive]
  [Pretriangulated (hoFunctor.obj D.obj)]
  [LocallySmall.{w} (hoFunctor.obj D.obj)]
  [HasCoproducts.{w} (hoFunctor.obj D.obj)]



/-- **The t-structure on an Ind-completion of coherent objects.** -/
theorem indCompletion_tStructure
    (φ : SuspensionIso C.obj (shiftFunctor (hoFunctor.obj C.obj) (1 : ℤ)))
    (hdist : ∀ T : Triangle (hoFunctor.obj C.obj), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (ψ : SuspensionIso D.obj (shiftFunctor (hoFunctor.obj D.obj) (1 : ℤ)))
    (hdist' : ∀ T : Triangle (hoFunctor.obj D.obj), T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)
    (hC : IsStableCategory C.obj) (hD : IsStableCategory D.obj)
    (hcC : SSet.IsCocomplete.{w} C.obj) (hcD : SSet.IsCocomplete.{w} D.obj)
    {S : Set (D.obj _⦋0⦌)} {P' : Set (D.obj _⦋0⦌)}
    {j : (fullSubcomplex D.obj S : SSet.{u}) ⟶ C.obj} (hj : IsIndCompletion.{w} j) (F : C ⟶ D)
    (hF : SSet.PreservesSmallColimits.{w} F.hom)
    (hψ : SSet.NatEquiv (j ≫ F.hom) (fullSubcomplex D.obj S).ι)
    (hcpt : ∀ x, SSet.IsCardinalCompact.{w} Cardinal.aleph0 x →
      ∃ a, Nonempty (hoObj (j.app (op ⦋0⦌) a) ≅ hoObj x))
    {ι : Type w} (g : ι → (fullSubcomplex D.obj S : SSet.{u}) _⦋0⦌)
    (hg : ∀ s ∈ S, ∃ i, Nonempty (hoObj (g i).1 ≅ hoObj s))
    (hS : S.Nonempty) {t : TStructure (hoFunctor.obj D.obj)}
    (hP' : P' = {y | t.le 0 (hoObj y)})
    {β : Type*} (h : β → (hoFunctor.obj D.obj) ⥤ AddCommGrpCat.{v}) [∀ b, (h b).IsHomological]
    (hle : ∀ Y, t.le 0 Y ↔ ∀ b (n : ℤ), 0 < n → IsZero ((h b).obj (Y⟦n⟧)))
    (hge : ∀ Y, t.ge 0 Y ↔ ∀ b (n : ℤ), n < 0 → IsZero ((h b).obj (Y⟦n⟧)))
    (hsupp : ∀ b (J : Type w) (Y : J → (hoFunctor.obj D.obj)) (x : (h b).obj (∐ Y)),
      ∃ s : Finset J, x = ∑ i ∈ s, (h b).map (CompactLocalizing.proj Y i ≫ Sigma.ι Y i) x)
    (htrunc : ∀ s ∈ S, ∀ n : ℤ, ∃ s₁ ∈ S, ∃ s₂ ∈ S, ∃ (a : hoObj s₁ ⟶ hoObj s)
      (b : hoObj s ⟶ hoObj s₂) (c : hoObj s₂ ⟶ (hoObj s₁)⟦(1 : ℤ)⟧),
        Triangle.mk a b c ∈ distTriang _ ∧ t.le n (hoObj s₁) ∧ t.ge (n + 1) (hoObj s₂))
    (hbdd : ∀ s ∈ S, ∃ a b : ℤ, t.ge a (hoObj s) ∧ t.le b (hoObj s))
    (hfin : ∀ s ∈ S, t.le 0 (hoObj s) → t.ge 0 (hoObj s) →
      ∃ E : Finset (Σ b, (h b).obj (hoObj s)), ∀ Y, t.le 0 Y → t.ge 0 Y →
        ∀ f : hoObj s ⟶ Y, (∀ p ∈ E, (h p.1).map f p.2 = 0) → f = 0)
    (hsurj : ∀ Y (m : ℤ), t.ge m Y → ∀ b (y : (h b).obj Y),
      ∃ s ∈ S, ∃ (f : hoObj s ⟶ Y) (z : (h b).obj (hoObj s)), (h b).map f z = y) :
    let P := {x | F.hom.app (op ⦋0⦌) x ∈ P'}
    let Q := rightOrthogonal C.obj P
    let Q' := rightOrthogonal D.obj P'
    IsTStructure C.obj P Q ∧ IsTExact F.hom P Q P' Q' ∧
      IsClosedUnderFilteredColimits.{w} C.obj Q ∧
      (∀ n : ℤ, IsEquivalenceBetween F.hom (coconnectiveUpTo C.obj Q (-n))
        (coconnectiveUpTo D.obj Q' (-n))) ∧
      ((∀ s ∈ S, SSet.IsCardinalCompact.{w} Cardinal.aleph0 s) →
        (∀ Y, (∀ s ∈ S, ∀ f : hoObj s ⟶ Y, f = 0) → IsZero Y) → IsEquivalence F.hom) ∧
      (IsEquivalence F.hom → (∀ s ∈ S, SSet.IsCardinalCompact.{w} Cardinal.aleph0 s) ∧
        ∀ y, SSet.IsCardinalCompact.{w} Cardinal.aleph0 y →
          ∃ s ∈ S, Nonempty (hoObj s ≅ hoObj y)) := by
  subst hP'
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  obtain ⟨_, _, -, hff, hval, -⟩ := id hj
  obtain ⟨_, hTr⟩ := exists_isTriangulated_of_preservesSmallColimits hF
    hD.exists_zero φ ψ hC.exists_zero
    (hasColimitsOfShape_of_isCocomplete hcC fun _ => inferInstance)
    hdist hdist'
  obtain ⟨c, hbij⟩ := bijective_map_of_natEquiv hff hψ
  let T := (hoFunctor.map F.hom).toFunctor
  let K : ObjectProperty (hoFunctor.obj C.obj) := fun X : hoFunctor.obj C.obj =>
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 X.as.as
  have hp : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C.obj :=
    hasColimitsOfShape_of_isCocomplete hcC fun _ => inferInstance
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨hKiso, hKtri⟩ := isTriangulated_of_iff_isCardinalCompact φ hdist hC hp
    ⟨_, hval ⟨s₀, (vertex_mem_fullSubcomplex_iff _).2 hs₀⟩⟩ K fun _ => Iff.rfl
  let α := (fullSubcomplex D.obj S : SSet.{u}) _⦋0⦌
  have hS' : ∀ a : α, a.1 ∈ S := fun a => (vertex_mem_fullSubcomplex_iff _).1 a.2
  let mk : ∀ s ∈ S, α := fun s hs => ⟨s, (vertex_mem_fullSubcomplex_iff _).2 hs⟩
  let J : α → (hoFunctor.obj C.obj) := fun a => hoObj (j.app _ a)
  have hrep : ∀ X, K X → ∃ a, Nonempty (J a ≅ X) := fun X hX => hcpt X.as.as hX
  have hcompact : K ≤ CompactThick.factorsFiniteSums.{w} (hoFunctor.obj C.obj) := fun X hX =>
    @StableGeneration.factorsFiniteSums_of_isCardinalCompact C.obj _ _
      (inferInstanceAs (Preadditive (hoFunctor.obj C.obj)))
      (inferInstanceAs (HasZeroObject (hoFunctor.obj C.obj))) hcC X.as.as hX
  have hdet : ∀ Y, (∀ X, K X → ∀ f : X ⟶ Y, f = 0) → IsZero Y := fun Y hY => by
    obtain ⟨z, hz⟩ := hC.exists_zero
    have hzK : K (hoObj z) := K.prop_of_isZero (isZero_hoObj_of_isZeroVertex hz)
    exact @isZero_of_compact_homs _ C.obj _ _
      (inferInstanceAs (Preadditive (hoFunctor.obj C.obj))) j hj hcC z hz hzK Y.as.as
      fun x hx => hY (hoObj x) hx
  have hg' : ∀ a : α, ∃ i, Nonempty (hoObj (g i).1 ≅ hoObj a.1) := fun a => hg _ (hS' a)
  have hbdd' : ∀ a : α, ∃ l m : ℤ, t.ge l (hoObj a.1) ∧ t.le m (hoObj a.1) :=
    fun a => hbdd _ (hS' a)
  have H := isCoherentPart_of_representatives (J := J) (K := K) c hrep hval hbij g hg' t hbdd' h
    hcompact hdet hle hge hsupp
    (fun a n =>
      let ⟨s₁, hs₁, s₂, hs₂, p, q, r, hpq⟩ := htrunc _ (hS' a) n
      ⟨mk s₁ hs₁, mk s₂ hs₂, p, q, r, hpq⟩)
    (fun a => hfin _ (hS' a))
    (fun Y m hY b y =>
      let ⟨s, hs, f, z, hz⟩ := hsurj Y m hY b y
      ⟨mk s hs, f, z, hz⟩)
  obtain ⟨-, h₁, h₂, h₃, h₄⟩ := completion_of_isCoherentPart φ hdist ψ hC hD hcC F hF H
    (fun _ hx => hx) (fun {X Y} r hY => ⟨X, isCardinalCompact_of_retract r hY, ⟨Iso.refl _⟩⟩)
  refine ⟨h₁, h₂, h₃, h₄, fun hScpt hdet' => ?_, fun he => ⟨fun s hs => ?_, fun y hy => ?_⟩⟩
  · refine isEquivalence_of_isCoherentPart hcC hcD F hF H (fun i => ?_) fun Y hY => ?_
    · exact isCardinalCompact_of_retract (Retract.ofIso (c (g i.1))) (hScpt _ (hS' (g i.1)))
    · refine hdet' Y fun s hs f => ?_
      obtain ⟨i, n, ⟨e⟩⟩ := exists_shift_iso_of_representatives (J := J) (K := K) c hrep hval
        hbij g hg' t hbdd' (X := J (mk s hs)) (hval _)
      exact (cancel_epi (T.mapIso e ≪≫ c (mk s hs)).hom).1 ((hY i n _).trans comp_zero.symm)
  · exact isCardinalCompact_of_retract (Retract.ofIso (c (mk s hs)).symm)
      ((he.isCardinalCompact_iff Cardinal.aleph0.{w} _).2 (hval (mk s hs)))
  · obtain ⟨x, hx, ⟨e⟩⟩ := exists_iso_of_isEquivalence hcC hcD F hF H
      (fun {X Y} r hY => ⟨X, isCardinalCompact_of_retract r hY, ⟨Iso.refl _⟩⟩) he hy
    obtain ⟨a, ⟨e'⟩⟩ := hrep _ hx
    exact ⟨a.1, hS' a, ⟨(c a).symm ≪≫ T.mapIso e' ≪≫ e⟩⟩

end InfinityCat

end
