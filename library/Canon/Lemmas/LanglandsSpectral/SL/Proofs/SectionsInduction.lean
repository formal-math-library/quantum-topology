import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveTransport
import Canon.Lemmas.InfinityCat.AltSliceArrows
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.AffineTriples
import Canon.Lemmas.LanglandsSpectral.SL.SectionDescent
import Canon.Lemmas.LanglandsSpectral.SL.SectionsBase
import Canon.Lemmas.LanglandsSpectral.SL.SectionsUnion
import Canon.Lemmas.LanglandsSpectral.SL.SieveExcision
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.NilpotentParts
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SectionsMapping

/-!
# Sections over a family exhausted by parts with sections

Let `z : Z ⟶ K` be a family over a quasicategory over algebras, exhausted by an increasing chain of
parts that starts with the image of a section, each later one obtained from the one before by
adding the image of a section and then excising: near every vertex the earlier part and the image
are cut out by two elements with nilpotent product.  If restriction to parts cut out by one
element is affine and restriction to the union of two such parts with nilpotent product is a
trivial fibration into affines, then the sections over the family of an affine left fibration are
affine over the base.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.rlp_restrictEnds_of_slices`: descent of sections tested on slices.
* `LanglandsSpectral.isAffineMorphism_endsPushforward_union`: adding the image of a section.
* `LanglandsSpectral.isAffineMorphism_endsPushforward_of_cuts`: the induction.
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction
open DerivedGeometry
open SSet (leftFibrations leftHornInclusions Quasicategory)

noncomputable section

namespace LanglandsSpectral

section

variable {K Z W : SSet.{u}} {z : Z ⟶ K} {p : W ⟶ Z}

/-- The pullbacks of a map along composable maps form a pullback square. -/
theorem isPullback_pullbackLift {A A' : SSet.{u}} {ι : A ⟶ Z} {ι' : A' ⟶ Z} (f : A ⟶ A')
    (h : f ≫ ι' = ι) :
    IsPullback (pullback.lift (pullback.fst p ι) (pullback.snd p ι ≫ f)
      (by rw [Category.assoc, h, pullback.condition]))
      (pullback.snd p ι) (pullback.snd p ι') f := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p ι')
  rw [pullback.lift_fst, h]
  exact IsPullback.of_hasPullback p ι

/-- **Descent tested on slices.**  Restriction of sections to a part of the family is a trivial
fibration when restriction of maps into the target on the slices of the family is one. -/
theorem rlp_restrictEnds_of_slices [Quasicategory K] [Quasicategory Z] {R : Z.Subcomplex}
    {W' : SSet.{u}} {p' : W' ⟶ (R : SSet.{u})} {i : W' ⟶ W} {z' : (R : SSet.{u}) ⟶ K}
    (hz : R.ι ≫ z = z') (sq : IsPullback i p' p R.ι) (hp : leftFibrations p)
    (h : ∀ γ : Z _⦋0⦌, Restricts (subι (sliceEnd γ) (R.preimage (sliceEnd γ))) (Over.mk p)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (restrictEnds hz sq).left := by
  refine rlp_restrictEnds_of_restricts hz sq hp fun y => ?_
  let q : (Δ[0] : SSet.{u}) ⟶ K := SSet.const y
  let τ : arrowTriples q z ⟶ Z := tripleEnd q z
  have hτ : leftFibrations τ :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ (leftFibrations_sliceEnd y)
  have key : Restricts (subι τ (R.preimage τ)) (Over.mk p) :=
    restricts_of_slices hτ _ hp fun x => by
      refine ⟨R.preimage (sliceEnd (τ.app _ x)), ?_, h _⟩
      rw [← SSet.Subcomplex.preimage_comp, ← SSet.Subcomplex.preimage_comp, sliceMap_sliceEnd]
  let e := (isPullback_fromPreimage τ R).isoIsPullback _ _
    (isPullback_endMap q R.ι hz : IsPullback (endMap q R.ι hz) (tripleEnd q z') τ R.ι)
  refine Restricts.of_arrowIso (Arrow.isoMk
    (Over.isoMk e ?_ : Over.mk ((R.preimage τ).ι ≫ τ) ≅ Over.mk (tripleEnd q z' ≫ R.ι))
    (Over.isoMk (Iso.refl _) ?_) ?_) key
  · change e.hom ≫ tripleEnd q z' ≫ R.ι = (R.preimage τ).ι ≫ τ
    rw [← Category.assoc, IsPullback.isoIsPullback_hom_snd, SSet.Subcomplex.fromPreimage_ι]
  · exact Category.id_comp _
  · refine Over.OverMorphism.ext ?_
    change e.hom ≫ endMap q R.ι hz = (R.preimage τ).ι ≫ 𝟙 _
    rw [IsPullback.isoIsPullback_hom_fst, Category.comp_id]

variable {s : K ⟶ Z}

/-- The values of a section that is a left fibration are closed under targets of edges, and a
simplex that starts at a value is one. -/
theorem mem_range_of_vertexZero (hs : leftFibrations s) {n : ℕ} (x : (Δ[n] : SSet.{u}) ⟶ Z)
    (hx : x.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) ∈ Set.range (s.app (op ⦋0⦌))) :
    ∃ σ : (Δ[n] : SSet.{u}) ⟶ K, σ ≫ s = x := by
  obtain ⟨y, hy⟩ := hx
  have := leftAnodyne_vertexZero n _ hs
  have sq : CommSq (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K)
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) s x :=
    ⟨by rw [SSet.const_comp, SSet.const_comp, hy]⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- The values of a section that is a left fibration are closed under targets of edges. -/
theorem mem_range_of_edge (hs : leftFibrations s) (γ γ' : Z _⦋0⦌) (e : SSet.Edge γ γ')
    (h : γ ∈ Set.range (s.app (op ⦋0⦌))) : γ' ∈ Set.range (s.app (op ⦋0⦌)) := by
  obtain ⟨σ, hσ⟩ := mem_range_of_vertexZero hs (SSet.yonedaEquiv.symm e.edge) (by
    rw [← δ_one_yonedaEquiv, Equiv.apply_symm_apply]
    exact e.src_eq.symm ▸ h)
  refine ⟨σ.app _ (SSet.stdSimplex.obj₀Equiv.symm 1), ?_⟩
  rw [← NatTrans.comp_app_apply σ s, hσ, ← δ_zero_yonedaEquiv, Equiv.apply_symm_apply]
  exact e.tgt_eq

/-- The full part on the values of a section that is a left fibration consists of its values. -/
theorem fullSubcomplex_range_le (hs : leftFibrations s) :
    fullSubcomplex Z (Set.range (s.app (op ⦋0⦌))) ≤ SSet.Subcomplex.range s := by
  rintro ⟨⟨n⟩⟩ x hx
  obtain ⟨σ, hσ⟩ := mem_range_of_vertexZero hs (SSet.yonedaEquiv.symm x) (by
    have := hx (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
    rwa [← SSet.yonedaEquiv_symm_app_objEquiv_symm] at this)
  exact ⟨SSet.yonedaEquiv σ, by rw [← SSet.yonedaEquiv_comp, hσ, Equiv.apply_symm_apply]⟩

/-- A family all whose points are values of a section is the base. -/
theorem isIso_of_range_eq_univ (hsz : s ≫ z = 𝟙 K) (hs : leftFibrations s)
    (h : Set.range (s.app (op ⦋0⦌)) = Set.univ) : IsIso z := by
  refine ⟨s, SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_, hsz⟩
  obtain ⟨y, rfl⟩ := fullSubcomplex_range_le hs m
    (show x ∈ (fullSubcomplex Z (Set.range (s.app (op ⦋0⦌)))).obj m from fun _ => by simp [h])
  exact congrArg (s.app m) (ConcreteCategory.congr_hom (NatTrans.congr_app hsz m) y)

/-- A section that is a left fibration lifts to a part closed under targets of edges that contains
its values. -/
theorem exists_lift_section (hsz : s ≫ z = 𝟙 K) (hs : leftFibrations s) {P : Set (Z _⦋0⦌)}
    (hP : ∀ y, s.app _ y ∈ P) :
    ∃ t : K ⟶ (fullSubcomplex Z P : SSet.{u}), t ≫ (fullSubcomplex Z P).ι ≫ z = 𝟙 K ∧
      leftFibrations t ∧
      Set.range (t.app (op ⦋0⦌)) =
        (fullSubcomplex Z P).ι.app _ ⁻¹' Set.range (s.app (op ⦋0⦌)) := by
  let t : K ⟶ (fullSubcomplex Z P : SSet.{u}) :=
    SSet.Subcomplex.lift s (range_le_fullSubcomplex _ hP)
  have ht : t ≫ (fullSubcomplex Z P).ι = s := SSet.Subcomplex.lift_ι _ _
  refine ⟨t, by rw [reassoc_of% ht, hsz], ?_, Set.ext fun x => ?_⟩
  · refine MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (g := s) (g' := t) (f' := 𝟙 K) (f := (fullSubcomplex Z P).ι) ?_ hs
    exact IsPullback.mk' (by rw [Category.id_comp, ht])
      (fun _ _ _ e _ => by simpa only [Category.comp_id] using e)
      fun _ a b e => ⟨a, Category.comp_id _, (cancel_mono (fullSubcomplex Z P).ι).1 (by
        rw [Category.assoc, ht]; exact e)⟩
  · exact ⟨fun ⟨y, hy⟩ => ⟨y, congrArg ((fullSubcomplex Z P).ι.app _) hy⟩,
      fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩

/-- **Adding the image of a section.**  If sections over a part are affine over the base and
restriction to its inverse image under a section is affine, sections over the union of the part
with the image of the section are affine. -/
theorem isAffineMorphism_endsPushforward_union [Quasicategory K] [Quasicategory Z]
    (hp : leftFibrations p)
    {Q : Set (Z _⦋0⦌)} (hQ : ∀ γ γ', SSet.Edge γ γ' → γ ∈ Q → γ' ∈ Q) (hsz : s ≫ z = 𝟙 K)
    (hs : leftFibrations s)
    (hpa : IsAffineMorphism p)
    (hres : ∀ W' : Over K, leftFibrations W'.hom → IsAffineMorphism W'.hom → IsAffineMorphism
      (precomp (partInclusion (fullSubcomplex K (s.app _ ⁻¹' Q))) W').left)
    (h : IsAffineMorphism (endsPushforward ((fullSubcomplex Z Q).ι ≫ z)
      (pullback.snd p (fullSubcomplex Z Q).ι)).hom) :
    IsAffineMorphism
      (endsPushforward ((fullSubcomplex Z (Q ∪ Set.range (s.app _))).ι ≫ z)
        (pullback.snd p (fullSubcomplex Z (Q ∪ Set.range (s.app _))).ι)).hom := by
  have hrange := mem_range_of_edge hs
  let U := fullSubcomplex Z (Q ∪ Set.range (s.app (op ⦋0⦌)))
  let Z₁ := fullSubcomplex Z Q
  let D := fullSubcomplex K (s.app _ ⁻¹' Q)
  have h₁ : Z₁ ≤ U := fun _ _ hx v => Or.inl (hx v)
  let c : (Z₁ : SSet.{u}) ⟶ (U : SSet.{u}) := SSet.Subcomplex.homOfLE h₁
  let d : K ⟶ (U : SSet.{u}) :=
    SSet.Subcomplex.lift s (range_le_fullSubcomplex _ fun y => Or.inr ⟨y, rfl⟩)
  have hc : c ≫ U.ι = Z₁.ι := SSet.Subcomplex.homOfLE_ι _
  have hd : d ≫ U.ι = s := SSet.Subcomplex.lift_ι _ _
  have hDQ : SSet.Subcomplex.range (D.ι ≫ s) ≤ Z₁ := range_le_fullSubcomplex _ fun x =>
    (vertex_mem_fullSubcomplex_iff (P := s.app _ ⁻¹' Q) x.1).1 x.2
  let a : (D : SSet.{u}) ⟶ (Z₁ : SSet.{u}) := SSet.Subcomplex.lift (D.ι ≫ s) hDQ
  have ha : a ≫ Z₁.ι = D.ι ≫ s := SSet.Subcomplex.lift_ι _ _
  have : Mono s := (SplitMono.mk z hsz).mono
  have : Mono a := by
    have : Mono (a ≫ Z₁.ι) := by rw [ha]; infer_instance
    exact mono_of_mono a Z₁.ι
  have : Mono d := by
    have : Mono (d ≫ U.ι) := by rw [hd]; infer_instance
    exact mono_of_mono d U.ι
  have sqD : IsPullback a D.ι c d := by
    refine IsPullback.mk' (by rw [← cancel_mono U.ι, Category.assoc, hc, ha, Category.assoc, hd])
      (fun _ _ _ _ e => (cancel_mono D.ι).1 e) fun T u v e => ?_
    have huv : u ≫ Z₁.ι = v ≫ s := by rw [← hc, ← hd, reassoc_of% e]
    have hv : SSet.Subcomplex.range v ≤ D := range_le_fullSubcomplex _ fun x => by
      change s.app _ (v.app _ x) ∈ Q
      rw [← NatTrans.comp_app_apply v s, ← huv]
      exact (vertex_mem_fullSubcomplex_iff (P := Q) _).1 (u.app _ x).2
    refine ⟨SSet.Subcomplex.lift v hv, ?_, SSet.Subcomplex.lift_ι _ _⟩
    rw [← cancel_mono Z₁.ι, Category.assoc, ha, SSet.Subcomplex.lift_ι_assoc, huv]
  have H : IsPushout a D.ι c d :=
    { w := sqD.w
      isColimit' := ⟨evaluationJointlyReflectsColimits _ fun n => by
        refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
        refine Types.isPushout_of_isPullback_of_mono' (sqD.map ((evaluation _ _).obj n)) ?_ ?_
        · refine Set.eq_univ_of_forall fun x => ?_
          have hx : x.1 ∈ (fullSubcomplex Z Q ⊔ fullSubcomplex Z (Set.range (s.app _))).obj n :=
            (congrArg (fun S : Z.Subcomplex => x.1 ∈ S.obj n)
              (fullSubcomplex_union hQ hrange)).mp x.2
          rcases hx with hx | hx
          · exact Or.inl ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
          · obtain ⟨y, hy⟩ := fullSubcomplex_range_le hs n hx
            exact Or.inr ⟨y, Subtype.ext hy⟩
        · intro x y _ _ e
          exact (mono_iff_injective (d.app n)).1 inferInstance e⟩ }
  have hp₂ : leftFibrations (pullback.snd p s) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hp
  let W₂ : Over K := Over.mk (pullback.snd p s)
  refine isAffineMorphism_endsPushforward_of_isPushout (a := a) (b := D.ι) (c := c) (d := d)
    (z₀ := D.ι) (z₁ := Z₁.ι ≫ z) (z₂ := 𝟙 K)
    (by rw [← Category.assoc, ha, Category.assoc, hsz, Category.comp_id]) (Category.comp_id _)
    (by rw [← Category.assoc, hc]) (by rw [← Category.assoc, hd, hsz])
    (isPullback_pullbackLift a ha) (isPullback_pullbackLift D.ι rfl)
    (isPullback_pullbackLift c hc) (isPullback_pullbackLift d hd) H ?_
    (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hp) h ?_
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc]
      erw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
    · simp only [Category.assoc]
      erw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd_assoc]
      simp only [Category.assoc, sqD.w]
  · have : IsIso (Over.mk (𝟙 K)).hom := ⟨𝟙 K, Category.id_comp _, Category.id_comp _⟩
    exact isAffineMorphism_restrictEnds_of_precomp (N := Over.mk (𝟙 K))
      (N' := Over.mk D.ι) (W := W₂) (j := partInclusion D) (i := 𝟙 _) hp₂
      (IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩)
      (isPullback_pullbackLift D.ι rfl) (isPullback_pullbackLift D.ι rfl) (Category.comp_id _)
      (hres W₂ hp₂ (hpa.of_isPullback (IsPullback.of_hasPullback p s) hs))

end

section

variable {k : Type u} [CommRing k] {B K : SSet.{u + 1}} [Quasicategory B] [Quasicategory K]
  (π : B ⟶ nerve (CommAlgCat.{u} k)) {v : K ⟶ B}

/-- **Sections over an exhausted family are affine.**  The chain `Q` starts with the image of a
section and ends with everything; each step adds the image of a section and excises two cuts with
nilpotent product. -/
theorem isAffineMorphism_endsPushforward_of_cuts (hv : leftFibrations v)
    (hB : ∀ (b : B _⦋0⦌) (a : pointRing π (𝟙 B) b) (W' : Over (slice b)),
      leftFibrations W'.hom → IsAffineMorphism W'.hom →
        IsAffineMorphism (precomp (partInclusion (fullSubcomplex _ (nilArrows π a))) W').left)
    (hexc : ∀ (S : SSet.{u + 1}) (q : S ⟶ B), leftFibrations q → ∀ x : S _⦋0⦌,
      IsStronglyInitial x → ∀ (a b : pointRing π q x), IsNilpotent (a * b) →
      ∀ P Q : Set (S _⦋0⦌), (∀ y y', SSet.Edge y y' → y ∈ P → y' ∈ P) →
      (∀ y y', SSet.Edge y y' → y ∈ Q → y' ∈ Q) →
      (∀ y (e : SSet.Edge x y), y ∈ P ↔ IsNilpotent ((pointMap π q e).hom a)) →
      (∀ y (e : SSet.Edge x y), y ∈ Q ↔ IsNilpotent ((pointMap π q e).hom b)) →
      ∀ W : Over S, leftFibrations W.hom → (∃ w : W.left _⦋0⦌, IsStronglyInitial w) →
        Restricts (partInclusion (fullSubcomplex S (P ∪ Q))) W)
    (n : ℕ) {Z W : SSet.{u + 1}} (z : Z ⟶ K) (hz : leftFibrations z) (p : W ⟶ Z)
    (hp : leftFibrations p) (hpa : IsAffineMorphism p) (Q : ℕ → Set (Z _⦋0⦌))
    (h0 : ∃ s : K ⟶ Z, s ≫ z = 𝟙 K ∧ leftFibrations s ∧ Q 0 = Set.range (s.app _))
    (hn : Q n = Set.univ) (hQ : ∀ i γ γ', SSet.Edge γ γ' → γ ∈ Q i → γ' ∈ Q i)
    (hstep : ∀ i, i < n → Q i ⊆ Q (i + 1) ∧ ∃ s : K ⟶ Z, s ≫ z = 𝟙 K ∧ leftFibrations s ∧
      (∀ y, s.app _ y ∈ Q (i + 1)) ∧ ∀ γ ∈ Q (i + 1), ∃ a b : pointRing π (z ≫ v) γ,
        IsNilpotent (a * b) ∧
          ∀ γ' (e : SSet.Edge γ γ'),
            (γ' ∈ Q i ↔ IsNilpotent ((pointMap π (z ≫ v) e).hom a)) ∧
            (γ' ∈ Set.range (s.app _) ↔ IsNilpotent ((pointMap π (z ≫ v) e).hom b))) :
    IsAffineMorphism (endsPushforward z p).hom := by
  induction n generalizing Z W with
  | zero =>
    obtain ⟨s, hsz, hs, hs₀⟩ := h0
    have := isIso_of_range_eq_univ hsz hs (hs₀.symm.trans hn)
    have := quasicategory_of_leftFibrations hz
    exact isAffineMorphism_endsPushforward_of_isIso z p hp
      (hpa.comp (isAffineMorphism_of_iso (asIso z)))
  | succ m ih =>
    have := quasicategory_of_leftFibrations hz
    obtain ⟨-, s, hsz, hs, -, hcut⟩ := hstep m (Nat.lt_succ_self m)
    have hall : ∀ γ : Z _⦋0⦌, γ ∈ Q (m + 1) := fun γ => by rw [hn]; trivial
    -- sections over the part before the last
    let Z₁ := fullSubcomplex Z (Q m)
    have hι : leftFibrations Z₁.ι := leftFibrations_fullSubcomplex_ι _ (hQ m)
    have hmono : ∀ i j, i ≤ j → j ≤ m + 1 → Q i ⊆ Q j := fun i j hij hj => by
      induction hij with
      | refl => exact subset_rfl
      | @step l hl ihl => exact (ihl (by omega)).trans (hstep l (by omega)).1
    have h₁ : IsAffineMorphism (endsPushforward (Z₁.ι ≫ z) (pullback.snd p Z₁.ι)).hom := by
      refine ih _ (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hι hz) _
        (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hp)
        (hpa.of_isPullback (IsPullback.of_hasPullback p Z₁.ι) hι)
        (fun i => Z₁.ι.app _ ⁻¹' Q i) ?_
        (Set.eq_univ_of_forall fun x => (vertex_mem_fullSubcomplex_iff (P := Q m) x.1).1 x.2)
        (fun i γ γ' e hγ => hQ i _ _ (e.map Z₁.ι) hγ) fun i hi => ?_
      · obtain ⟨s₀, hs₀z, hs₀, hQ₀⟩ := h0
        obtain ⟨t₀, h₁, h₂, h₃⟩ := exists_lift_section hs₀z hs₀ (P := Q m)
          fun y => hmono 0 m (Nat.zero_le m) (Nat.le_succ m) (hQ₀ ▸ ⟨y, rfl⟩)
        exact ⟨t₀, h₁, h₂, by rw [h₃, hQ₀]⟩
      · obtain ⟨hle, t, htz, ht, htQ, htcut⟩ := hstep i (Nat.lt_succ_of_lt hi)
        obtain ⟨t₁, h₁, h₂, h₃⟩ := exists_lift_section htz ht (P := Q m)
          fun y => hmono (i + 1) m hi (Nat.le_succ m) (htQ y)
        refine ⟨Set.preimage_mono hle, t₁, h₁, h₂, fun y => ?_, fun γ hγ => ?_⟩
        · obtain ⟨y', hy'⟩ := h₃.subset ⟨y, rfl⟩
          rw [Set.mem_preimage, ← hy']
          exact htQ y'
        · obtain ⟨a, b, hab, hiff⟩ := htcut (Z₁.ι.app _ γ) hγ
          refine ⟨a, b, hab, fun γ' e => ⟨(hiff _ (e.map Z₁.ι)).1, ?_⟩⟩
          rw [h₃]
          exact (hiff _ (e.map Z₁.ι)).2
    -- restriction along the section
    have hres : ∀ W' : Over K, leftFibrations W'.hom → IsAffineMorphism W'.hom → IsAffineMorphism
        (precomp (partInclusion (fullSubcomplex K (s.app _ ⁻¹' Q m))) W').left := by
      intro W' hW' hWa'
      have key : ∀ y : K _⦋0⦌, ∃ a : pointRing π (s ≫ z ≫ v) y, ∀ y' (e : SSet.Edge y y'),
          y' ∈ s.app _ ⁻¹' Q m ↔ IsNilpotent ((pointMap π (s ≫ z ≫ v) e).hom a) := fun y => by
        obtain ⟨a, _, _, hiff⟩ := hcut (s.app _ y) (hall _)
        exact ⟨a, fun y' e => (hiff _ (e.map s)).1⟩
      rw [reassoc_of% hsz] at key
      exact isAffineMorphism_partInclusion_of_nilArrows π hv hB
        (fun _ _ e hy => hQ m _ _ (e.map s) hy) key hW' hWa'
    have hU := isAffineMorphism_endsPushforward_union hp (hQ m) hsz hs hpa hres h₁
    -- excision
    let U := fullSubcomplex Z (Q m ∪ Set.range (s.app (op ⦋0⦌)))
    have hr : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
        (restrictEnds (z' := U.ι ≫ z) rfl (IsPullback.of_hasPullback p U.ι)).left := by
      refine rlp_restrictEnds_of_slices _ _ hp fun γ => ?_
      have := quasicategory_slice γ
      obtain ⟨x₀, hx₀, -⟩ := InfinityCat.exists_isStronglyInitial_slice γ
      have := isIso_altSliceOfSlice γ
      let x := (inv (altSliceOfSlice γ)).app _ x₀
      have hx : IsStronglyInitial x := (isStronglyInitial_app_iff_of_isIso _ x₀).2 hx₀
      obtain ⟨a, b, hab, hiff⟩ := hcut ((sliceEnd γ).app _ x) (hall _)
      obtain ⟨w, hw⟩ := hpa.exists_isStronglyInitial_pullback (leftFibrations_sliceEnd γ) hx
      have hW : leftFibrations (pullback.snd p (sliceEnd γ)) :=
        MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hp
      have key := hexc (slice γ) (sliceEnd γ ≫ z ≫ v)
        (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ (leftFibrations_sliceEnd γ)
          (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hz hv)) x hx a b hab
        ((sliceEnd γ).app _ ⁻¹' Q m) ((sliceEnd γ).app _ ⁻¹' Set.range (s.app _))
        (fun _ _ e hy => hQ m _ _ (e.map _) hy)
        (fun _ _ e hy => mem_range_of_edge hs _ _ (e.map _) hy)
        (fun _ e => (hiff _ (e.map _)).1) (fun _ e => (hiff _ (e.map _)).2)
        (Over.mk (pullback.snd p (sliceEnd γ))) hW
        ⟨_, (isStronglyInitial_app_iff_of_isIso (pullbackSymmetry _ _).hom w).2 hw⟩
      have := (restricts_over_pullback_iff (W := Over.mk p) _).1 key
      have eU : U.preimage (sliceEnd γ) = fullSubcomplex (slice γ)
          ((sliceEnd γ).app _ ⁻¹' Q m ∪ (sliceEnd γ).app _ ⁻¹' Set.range (s.app _)) :=
        (preimage_fullSubcomplex_eq (sliceEnd γ) (𝟙 _) fun _ => Iff.rfl).trans
          (Subfunctor.ext rfl)
      rw [eU]
      exact Restricts.of_arrowIso (Arrow.isoMk (Over.isoMk (Iso.refl _) (by simp))
        (Over.isoMk (Iso.refl _) (by simp)) (by ext1; simp)) this
    have := quasicategory_of_leftFibrations (endsPushforward.leftFibrations_hom (z := z) hp)
    have := quasicategory_of_leftFibrations (endsPushforward.leftFibrations_hom (z := U.ι ≫ z)
      (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) p U.ι hp))
    rw [← Over.w (restrictEnds (z' := U.ι ≫ z) rfl (IsPullback.of_hasPullback p U.ι))]
    exact (isAffineMorphism_of_isEquivalence (isEquivalence_of_trivialFibration _ fun _ =>
      hr _ (MorphismProperty.monomorphisms.infer_property _))).comp hU

end

end LanglandsSpectral

end
