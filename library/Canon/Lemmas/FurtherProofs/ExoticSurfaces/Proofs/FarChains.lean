/-
Products of integral chains of records side by side, and cobordisms beside far records.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Split.Induction
import Canon.Lasagna.KhovanovTheory.Proofs.Split.ShownCylinder
import Canon.Lemmas.BarNatan.Union.ProductNatural
import Canon.Lemmas.BarNatan.Union.StepCoefficient
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.RecordValues

/-!
# Cobordisms beside far records and products of cycles

A cobordism beside a record far to the right carries the product of two cycles to the product of
the cycle to which the cobordism carries the first with the second, up to sign and boundaries.

## Main definitions and results

* `FurtherProofs.ExoticSurfaces.CarriesFar`, `carriesFar`.
-/

noncomputable section

open CategoryTheory BarNatan Lasagna
open scoped Manifold
open Canon.LinkHomology (Chains isPlanar_diagram khovanovDifferential heightPart heightPart_mem
  khovanovDifferential_mem_heightChains sum_heightPart supportProjection_apply heightChains)
open OrientedTangleDiagram (Union)
open TopologicalFour.BallSurfaces

namespace FurtherProofs.ExoticSurfaces

/-- A boundary in one height is that of a chain in the height below. -/
theorem khovanovDifferential_heightPart_of_mem {R : Type*} [CommRing R] {D : Canon.LinkDiagram}
    (hD : D.IsPlanar) {r : ℤ} {v : Chains R D}
    (hv : khovanovDifferential R D v ∈ heightChains R D (r + 1)) :
    khovanovDifferential R D (heightPart R D r v) = khovanovDifferential R D v := by
  funext g
  by_cases hg : g.homologicalDegree = r + 1
  swap
  · rw [hv g hg]
    exact khovanovDifferential_mem_heightChains hD (heightPart_mem r v) g hg
  have h := congrFun (congrArg (khovanovDifferential R D) (sum_heightPart v)) g
  rw [map_sum, Finset.sum_apply] at h
  rw [← h]
  refine (Finset.sum_eq_single r
    (fun s _ hs => khovanovDifferential_mem_heightChains hD (heightPart_mem s v) g fun e =>
      hs (by omega)) fun hr => ?_).symm
  rw [show heightPart R D r v = 0 from funext fun g' =>
    (supportProjection_apply v g').trans (if_neg fun e =>
      hr (Finset.mem_image.2 ⟨g', Finset.mem_univ _, e⟩)), map_zero, Pi.zero_apply]

variable {so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)}
  {X X' Y : DrawnRecord} {W W' : OrientedTangleDiagram []}

/-- A chain of a record whose labelled states bound is a boundary. -/
theorem exists_d_eq_of_mem_range {r : ℤ} {a : (X.diagram.chainsOver ℤ (so X.diagram)).X (r + 1)}
    (h : recordChains so X (r + 1) a ∈
      LinearMap.range (khovanovDifferential ℤ X.frame.drawnDiagram.diagram)) :
    ∃ c, (X.diagram.chainsOver ℤ (so X.diagram)).d r (r + 1) c = a := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨c, hc⟩ := exists_recordChains_eq (so := so) (X := X) (heightPart_mem r w)
  refine ⟨c, recordChains_injective (r + 1) ?_⟩
  rw [← khovanovDifferential_recordChains, hc, ← hw]
  exact khovanovDifferential_heightPart_of_mem (isPlanar_diagram X.frame.drawnDiagram)
    (hw ▸ recordChains_mem (r + 1) a)

/-- The boundary of a product with a cycle. -/
theorem d_pairing_of_right {R : Type} [CommRing R] {K L M : CochainComplex (ModuleCat.{0} R) ℤ}
    {f : CochainComplex.BilinearFamily K L M} (hf : CochainComplex.IsPairing f) {p q n : ℤ}
    (h : p + q = n) (h' : p + 1 + q = n + 1) (x : K.X p) {y : L.X q} (hy : L.d q (q + 1) y = 0) :
    M.d n (n + 1) (f p q n h x y) = f (p + 1) q (n + 1) h' (K.d p (p + 1) x) y := by
  refine (hf p q n h x y).trans ?_
  rw [show (L.d q (q + 1)).hom y = 0 from hy, map_zero, smul_zero, add_zero]

variable (u : X.diagram.Union Y.diagram W) (u' : X'.diagram.Union Y.diagram W')
  (h : X.IsLeftOf Y) (h' : X'.IsLeftOf Y) {p q n : ℤ} (hn : p + q = n)
  {a : (X.diagram.chainsOver ℤ (so X.diagram)).X p}
  {a' : (X'.diagram.chainsOver ℤ (so X'.diagram)).X p}
  {y : (Y.diagram.chainsOver ℤ (so Y.diagram)).X q}

/-- The product of two cycles is a cycle. -/
theorem d_pairing_eq_zero (ha : (X.diagram.chainsOver ℤ (so X.diagram)).d p (p + 1) a = 0)
    (hy : (Y.diagram.chainsOver ℤ (so Y.diagram)).d q (q + 1) y = 0) :
    (W.chainsOver ℤ (so W)).d n (n + 1)
      (u.pairing ℤ (so X.diagram) (so Y.diagram) (so W) p q n hn a y) = 0 := by
  refine (d_pairing_of_right (u.isPairing ℤ _ _ _) hn (by omega) a hy).trans ?_
  rw [ha, map_zero, LinearMap.zero_apply]

/-- Products with a cycle keep the agreement. -/
theorem agreeUpToSign_pairing {b : (X.diagram.chainsOver ℤ (so X.diagram)).X p}
    (hab : AgreeUpToSign (D := X.frame.drawnDiagram.diagram) (recordChains so X p a)
      (recordChains so X p b))
    (hy : (Y.diagram.chainsOver ℤ (so Y.diagram)).d q (q + 1) y = 0) :
    AgreeUpToSign (D := (X.beside Y u h).frame.drawnDiagram.diagram)
      (recordChains so (X.beside Y u h) n (u.pairing ℤ (so _) (so _) (so _) p q n hn a y))
      (recordChains so (X.beside Y u h) n (u.pairing ℤ (so _) (so _) (so _) p q n hn b y)) := by
  obtain ⟨ε, hε⟩ := hab
  obtain ⟨p, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, (sub_add_cancel p 1).symm⟩
  obtain ⟨n, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, (sub_add_cancel n 1).symm⟩
  rw [← map_zsmul, ← map_sub] at hε
  obtain ⟨c, hc⟩ := exists_d_eq_of_mem_range hε
  let P := AddMonoidHom.mk' (fun a => recordChains so (X.beside Y u h) (n + 1)
      (u.pairing ℤ (so _) (so _) (so _) (p + 1) q (n + 1) hn a y)) fun a b =>
    (congrArg (recordChains so (X.beside Y u h) (n + 1))
      (LinearMap.congr_fun (map_add _ a b) y)).trans (map_add _ _ _)
  refine ⟨ε, ?_⟩
  show P a - (ε : ℤ) • P b ∈ _
  rw [← map_zsmul, ← map_sub, ← hc]
  exact ⟨_, (khovanovDifferential_recordChains (X := X.beside Y u h) n _).trans
    (congrArg (recordChains so (X.beside Y u h) (n + 1))
      (d_pairing_of_right (u.isPairing ℤ (so _) (so _) (so _)) (by omega) hn c hy))⟩

/-- **A shown step beside a still record** carries the product of two cycles as the step carries
the first. -/
theorem isValueAt_of_shown {σ : MovieStep X.diagram X'.diagram} {τ : MovieStep W W'}
    {E : Knot.LinkCobordism X.link X'.link}
    {E' : Knot.LinkCobordism (X.beside Y u h).link (X'.beside Y u' h').link}
    (hσ : σ.toKnot.IsShownBy X.frame X'.frame E)
    (hτ : τ.toKnot.IsShownBy (X.beside Y u h).frame (X'.beside Y u' h').frame E')
    (hne : ∀ (a : X.diagram.State) (a' : X'.diagram.State) (t t' : Y.diagram.State), t ≠ t' →
      τ.entry (u.state a t) (u'.state a' t') = 0)
    (heq : ∀ (a : X.diagram.State) (a' : X'.diagram.State) (t : Y.diagram.State)
        (z : Cobordism (X.diagram.smoothing a) (X'.diagram.smoothing a') →₀ ℤ),
        (CategoryTheory.Quotient.functor (localRel 0)).map
            (X := Cob3.freeOf (X.diagram.smoothing a))
            (Y := Cob3.freeOf (X'.diagram.smoothing a')) z = σ.entry a a' →
        τ.entry (u.state a t) (u'.state a' t) =
          ((-1 : ℤ) ^ ((X.diagram.numNegative + X'.diagram.numNegative) * cubeHeight t) *
              u.stateSign a t * u'.stateSign a' t) •
            (CategoryTheory.Quotient.functor (localRel 0)).map
              (X := Cob3.freeOf (W.smoothing (u.state a t)))
              (Y := Cob3.freeOf (W'.smoothing (u'.state a' t)))
              (z.mapDomain fun C => (C.disjointUnion (Y.diagram.cubeCob t t)).transport
                (u.smoothingIso a t) (u'.smoothingIso a' t)))
    (ha : (X.diagram.chainsOver ℤ (so X.diagram)).d p (p + 1) a = 0)
    (hy : (Y.diagram.chainsOver ℤ (so Y.diagram)).d q (q + 1) y = 0)
    (haa : IsValueAt so E a a') :
    IsValueAt so E' (r := n) (u.pairing ℤ (so _) (so _) (so _) p q n hn a y)
      (u'.pairing ℤ (so _) (so _) (so _) p q n hn a' y) := by
  have h₁ := isValueAt_step (so := so) (X := X.beside Y u h) (X' := X'.beside Y u' h') (r := n)
    (a := u.pairing ℤ (so _) (so _) (so _) p q n hn a y) hτ (d_pairing_eq_zero u hn ha hy)
  refine h₁.congr ((agreeUpToSign_pairing u' h' hn
    (haa.unique (isValueAt_step hσ ha) ha) hy).trans ?_)
  have h₂ := Union.pairing_natural_still ℤ (so X.diagram) (so Y.diagram) (so W) (so X'.diagram)
    (so W') u' (MovieStep.isChainMap_entry σ) (MovieStep.isChainMap_entry τ)
    (fun s t s' t' ht S T S' T' => Union.khovanovCoeff_step_ne hne s t s' t' ht S T S' T')
    (fun s t s' S T S' T' => Union.khovanovCoeff_step_eq heq s t s' S T S' T') p q n hn a y
  set c : ℤ := (-1) ^ ((X.diagram.numNegative + X'.diagram.numNegative) * Y.diagram.numNegative) *
    u.orientedSign * u'.orientedSign
  have hc : c * c = 1 := by
    have e := pow_add (-1 : ℤ) ((X.diagram.numNegative + X'.diagram.numNegative) *
      Y.diagram.numNegative) ((X.diagram.numNegative + X'.diagram.numNegative) *
        Y.diagram.numNegative)
    rw [Even.neg_one_pow ⟨_, rfl⟩] at e
    linear_combination
      -(u.orientedSign * u.orientedSign * (u'.orientedSign * u'.orientedSign)) * e +
        (u'.orientedSign * u'.orientedSign) * u.orientedSign_mul_self + u'.orientedSign_mul_self
  refine AgreeUpToSign.symm ⟨.mkOfMulEqOne c c hc, ?_⟩
  rw [sub_eq_zero.2]
  · exact zero_mem _
  exact (congrArg (recordChains so (X'.beside Y u' h') n)
    (h₂.trans (Int.cast_smul_eq_zsmul ℤ c _))).trans (map_zsmul _ _ _)

/-- Two unions of the same records have one product. -/
theorem isValueAt_change (v : X.diagram.Union Y.diagram W')
    (ha : (X.diagram.chainsOver ℤ (so X.diagram)).d p (p + 1) a = 0)
    (hy : (Y.diagram.chainsOver ℤ (so Y.diagram)).d q (q + 1) y = 0) :
    IsValueAt so (X := X.beside Y u h) (X' := X.beside Y v h)
      (Knot.LinkCobordism.cylinder (X.beside Y u h).link) (r := n)
      (u.pairing ℤ (so _) (so _) (so _) p q n hn a y)
      (v.pairing ℤ (so _) (so _) (so _) p q n hn a y) :=
  isValueAt_of_shown u v h h hn (DrawnRecord.isShownBy_cylinder X)
    (DrawnRecord.isShownBy_cylinder_beside u v h)
    (fun _ _ _ _ ht => u.relabelEntry_state_of_not v fun hc => ht (funext fun c => (hc.2 c).symm))
    (fun a a' t z hz => u.relabelEntry_still v X.diagram.isRelabelling_id a a' t z hz) ha hy
    (isValueAt_cylinder X a)

/-- Beside a record far to the right a cobordism carries the product of two cycles as it carries the
first. -/
def CarriesFar (X X' : DrawnRecord) (S : Knot.LinkCobordism X.link X'.link) : Prop :=
  ∃ b, ∀ Y : DrawnRecord, Y.IsFarRight b →
    ∀ (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
      {W W' : OrientedTangleDiagram []} (u : X.diagram.Union Y.diagram W)
      (u' : X'.diagram.Union Y.diagram W') (h : X.IsLeftOf Y) (h' : X'.IsLeftOf Y)
      (hav : S.AvoidsLink Y.link) {p q n : ℤ} (hn : p + q = n)
      {a : (X.diagram.chainsOver ℤ (so X.diagram)).X p}
      {a' : (X'.diagram.chainsOver ℤ (so X'.diagram)).X p}
      {y : (Y.diagram.chainsOver ℤ (so Y.diagram)).X q},
      (X.diagram.chainsOver ℤ (so X.diagram)).d p (p + 1) a = 0 →
      (Y.diagram.chainsOver ℤ (so Y.diagram)).d q (q + 1) y = 0 → IsValueAt so S a a' →
      IsValueAt so (X := X.beside Y u h) (X' := X'.beside Y u' h') (S.beside Y.link hav) (r := n)
        (u.pairing ℤ (so _) (so _) (so _) p q n hn a y)
        (u'.pairing ℤ (so _) (so _) (so _) p q n hn a' y)

private theorem carriesFar_step {σ : MovieStep X.diagram X'.diagram}
    {E : Knot.LinkCobordism X.link X'.link} (hσ : σ.toKnot.IsShownBy X.frame X'.frame E) :
    CarriesFar X X' E := by
  obtain ⟨A, hA, hAE⟩ := hσ.exists_beside
  obtain ⟨b, hb⟩ := DrawnRecord.exists_isFarRight_notMem hA
  refine ⟨b, fun Y hY so W W' u u' h h' hav p q n hn a a' y ha hy haa => ?_⟩
  obtain ⟨Z, Z', τ, v, v', hτ, hne, heq⟩ := exists_union_step σ Y.diagram
  obtain ⟨hF, hG, hE, hshow⟩ := hAE v.toCodeUnion v'.toCodeUnion Y.frame (hb Y hY)
  rw [← hτ] at hshow
  have ha' := haa.d_eq_zero ha
  refine (((isValueAt_change u h hn v ha hy).stack (X'' := X'.beside Y v' h')
    (isValueAt_of_shown v v' h h' hn hσ hshow hne heq ha hy haa)).stack
      (isValueAt_change v' h' hn u' ha' hy)).of_isotopicB ?_
  exact ((Knot.LinkCobordism.isotopic_cylinder_stack _).followedBy
    (Knot.LinkCobordism.isotopic_stack_cylinder _)).symm

/-- **Every cobordism carries far products** as it carries the first factors. -/
theorem carriesFar (X X' : DrawnRecord) (S : Knot.LinkCobordism X.link X'.link) :
    CarriesFar X X' S := by
  refine DrawnRecord.cobordism_induction (P := CarriesFar)
    (fun X => carriesFar_step (DrawnRecord.isShownBy_cylinder X))
    (fun σ E hE => carriesFar_step hE) ?_ ?_ X X' S
  · rintro X₀ X₁ X₂ S T ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
    obtain ⟨b₃, h₃⟩ := X₁.exists_isFarRight_isLeftOf
    obtain ⟨b₄, h₄⟩ := DrawnRecord.exists_isFarRight_avoidsLink S
    obtain ⟨b₅, h₅⟩ := DrawnRecord.exists_isFarRight_avoidsLink T
    refine ⟨max b₁ (max b₂ (max b₃ (max b₄ b₅))),
      fun Y hY so W W' u u' h h' hav p q n hn a a' y ha hy haa => ?_⟩
    obtain ⟨hY₁, hY₂, hY₃, hY₄, hY₅⟩ : Y.IsFarRight b₁ ∧ Y.IsFarRight b₂ ∧ Y.IsFarRight b₃ ∧
        Y.IsFarRight b₄ ∧ Y.IsFarRight b₅ := by
      refine ⟨hY.mono ?_, hY.mono ?_, hY.mono ?_, hY.mono ?_, hY.mono ?_⟩ <;> simp
    obtain ⟨V, ⟨v⟩⟩ := OrientedTangleDiagram.exists_union X₁.diagram Y.diagram
    obtain ⟨a₁, ha₁, h₀₁⟩ := exists_isValueAt (so := so) S ha
    obtain ⟨a₂, -, h₁₂⟩ := exists_isValueAt (so := so) T ha₁
    have e := IsValueAt.stack (X := X₀.beside Y u h) (X' := X₁.beside Y v (h₃ Y hY₃))
      (X'' := X₂.beside Y u' h') (h₁ Y hY₁ so u v h (h₃ Y hY₃) (h₄ Y hY₄) hn ha hy h₀₁)
        (h₂ Y hY₂ so v u' (h₃ Y hY₃) h' (h₅ Y hY₅) hn ha₁ hy h₁₂)
    exact (e.of_isotopicB (Knot.LinkCobordism.beside_stack_isotopicB (h₄ Y hY₄)
      (h₅ Y hY₅)).symm).congr (agreeUpToSign_pairing u' h' hn (haa.unique (h₀₁.stack h₁₂) ha) hy)
  · rintro X₀ X₁ S S' hSS' ⟨b₁, h₁⟩
    obtain ⟨B, hB, hBS⟩ := hSS'.exists_beside
    obtain ⟨b₂, h₂⟩ := DrawnRecord.exists_isFarRight_disjoint hB
    obtain ⟨b₃, h₃⟩ := DrawnRecord.exists_isFarRight_avoidsLink S
    refine ⟨max b₁ (max b₂ b₃), fun Y hY so W W' u u' h h' hav p q n hn a a' y ha hy haa => ?_⟩
    have hY₁ : Y.IsFarRight b₁ := hY.mono (by simp)
    have hY₂ : Y.IsFarRight b₂ := hY.mono (by simp)
    have hav' := h₃ Y (hY.mono (by simp))
    exact (h₁ Y hY₁ so u u' h h' hav' hn ha hy (haa.of_isotopicB hSS'.symm)).of_isotopicB
      (hBS Y.link hav' hav (h₂ Y hY₂))

end FurtherProofs.ExoticSurfaces

end
