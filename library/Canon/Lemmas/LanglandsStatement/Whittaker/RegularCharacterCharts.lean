import Canon.Lemmas.LanglandsStatement.Whittaker.CechClasses
import Canon.Lemmas.LanglandsStatement.Whittaker.RadicalCoordinate
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacterExistence

/-!
# Characters of `Bun_{N,F}` on any two charts

The character of maps `L_α → ω` is read on two charts of the curve. On two other affine opens that
cover the curve the crossed functions of a point are those of the charts, moved by the differences
that give the same classes. So the character can be read there with the same trace.

## Main results

* `LanglandsStatement.IsCechTrace.exists_forall_eq`: a trace on two other charts.
* `LanglandsStatement.IsCechTrace.exists_forall_isCharacterOn_iff`: characters on two other charts.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry ClassicalLanglands HopfAlgebra PositiveGradedBialgebra BunUnipotent.Cospan
open AlgebraicGeometry.Scheme.Modules (sectionRes HaveSameClass)
open scoped TensorProduct

namespace LanglandsStatement

section Trace

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {U₀ U₁ V₀ V₁ : C.left.Opens}

/-- **A trace can be read on any two charts.** -/
theorem IsCechTrace.exists_forall_eq {t : Γ(Scheme.canonicalBundle C.hom, U₀ ⊓ U₁) → k}
    (ht : IsCechTrace U₀ U₁ t) (h₀ : IsAffineOpen V₀) (h₁ : IsAffineOpen V₁) (h : V₀ ⊔ V₁ = ⊤) :
    ∃ t', IsCechTrace V₀ V₁ t' ∧ ∀ c c', HaveSameClass c c' → t' c' = t c := by
  have := (Scheme.isVectorBundle_canonicalBundle C.hom).isQuasicoherent
  obtain ⟨t', ht'⟩ := exists_isCechTrace (C := C) h₀ h₁ h
  obtain ⟨c₀, hc₀⟩ := ht.surjective 1
  obtain ⟨c₀', hc, hne⟩ := Scheme.Modules.exists_haveSameClass ht.sup_eq_top h₀ h₁ h c₀
  have hb : t' c₀' ≠ 0 := fun h0 ↦ by
    obtain ⟨p, q, hpq⟩ := (ht'.eq_zero_iff _).1 h0
    exact hne (fun a₀ a₁ e ↦ one_ne_zero (hc₀.symm.trans ((ht.eq_zero_iff _).2 ⟨a₀, a₁, e⟩)))
      p q hpq
  refine ⟨fun x ↦ (t' c₀')⁻¹ * t' x, ⟨h₀, h₁, h, fun x y ↦ ?_, fun a x ↦ ?_, fun y ↦ ?_,
    fun x ↦ ?_⟩, fun c c' hcc ↦ ?_⟩
  · rw [ht'.map_add, mul_add]
  · rw [ht'.map_smul, mul_left_comm]
  · obtain ⟨x, hx⟩ := ht'.surjective (t' c₀' * y)
    exact ⟨x, (congrArg _ hx).trans (inv_mul_cancel_left₀ hb y)⟩
  · rw [← ht'.eq_zero_iff, mul_eq_zero, or_iff_right (inv_ne_zero hb)]
  · have hsub {U U' : C.left.Opens} {t : Γ(Scheme.canonicalBundle C.hom, U ⊓ U') → k}
        (ht : IsCechTrace U U' t) (x y) : t (x - y) = t x - t y :=
      eq_sub_of_add_eq ((ht.map_add _ _).symm.trans (congrArg t (sub_add_cancel x y)))
    have h2 := hcc.sub (hc.map (Scheme.Modules.scale _ (algebraMap k (overSections C.hom ⊤) (t c))))
    obtain ⟨a₀, a₁, ha⟩ := (ht.eq_zero_iff _).1
      ((hsub ht c _).trans (by rw [ht.app_scale, hc₀, mul_one, sub_self]))
    have h3 := (ht'.eq_zero_iff _).2 ((ha ▸ h2).exists_sub_eq ht.sup_eq_top)
    rw [hsub ht', ht'.app_scale, sub_eq_zero] at h3
    exact (congrArg (_ * ·) h3).trans (by rw [mul_comm, mul_inv_cancel_right₀ hb])

end Trace

section Values

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.torusGroup C} {α : X} {a : H ⧸ P.borel} {U₀ U₁ : C.left.Opens}
  {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

/-- Sums of multiples of sections restrict. -/
private theorem totalRes_sum (A : BunUnipotentPoint P C F) {n : ℕ} (s : Fin n → A.borel.algebra)
    {U V : C.left.Opens} (h : V ≤ U)
    (p : Fin n → Γ(F.associatedBundle (FDComod.character k α), U)) :
    totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A h)
        (∑ j, scaledFunction A (s j) U (p j)) =
      ∑ j, scaledFunction A (s j) V (sectionRes _ h (p j)) :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ ↦ totalRes_scaledFunction A (s j) h (p j))

include hinj hr in
/-- Crossed functions moved by sections that make up for their difference come from one crossed
function. -/
private theorem exists_isCrossed_add (A : BunUnipotentPoint P C F) (hU : U₀ ⊔ U₁ = ⊤)
    {f₀ : borelFunctions A U₀} {f₁ : borelFunctions A U₁} {n : ℕ}
    {c : Fin n → Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁)}
    {s : Fin n → A.borel.algebra}
    (hf₀ : A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U₀) f₀)
    (hf₁ : A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U₁) f₁)
    (hf : totalRes _ A.borel.torsor.proj.left
        (preimageOpen_mono A (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) f₀ -
      totalRes _ A.borel.torsor.proj.left
        (preimageOpen_mono A (inf_le_right : U₀ ⊓ U₁ ≤ U₁)) f₁ =
      ∑ j, scaledFunction A (s j) (U₀ ⊓ U₁) (c j)) {V : C.left.Opens}
    {p₀ : Fin n → Γ(F.associatedBundle (FDComod.character k α), V ⊓ U₀)}
    {p₁ : Fin n → Γ(F.associatedBundle (FDComod.character k α), V ⊓ U₁)}
    (hp : ∀ j, sectionRes _ (inf_le_inf_left V inf_le_right) (p₁ j) -
        sectionRes _ (inf_le_inf_left V inf_le_left) (p₀ j) =
      sectionRes _ (inf_le_right : V ⊓ (U₀ ⊓ U₁) ≤ U₀ ⊓ U₁) (c j)) :
    ∃ g : borelFunctions A V,
      A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A V) g ∧
      totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (inf_le_left : V ⊓ U₀ ≤ V)) g =
        totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_right) f₀ +
          ∑ j, scaledFunction A (s j) _ (p₀ j) ∧
      totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (inf_le_left : V ⊓ U₁ ≤ V)) g =
        totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_right) f₁ +
          ∑ j, scaledFunction A (s j) _ (p₁ j) := by
  let E := A.borel.torsor
  have h₀ : V ⊓ (U₀ ⊓ U₁) ≤ V ⊓ U₀ := inf_le_inf_left V inf_le_left
  have h₁ : V ⊓ (U₀ ⊓ U₁) ≤ V ⊓ U₁ := inf_le_inf_left V inf_le_right
  have h₀₁ : V ⊓ (U₀ ⊓ U₁) ≤ U₀ ⊓ U₁ := inf_le_right
  obtain ⟨g, ⟨hg₀, hg₁⟩, -⟩ := existsUnique_overSections_glue
    (W := E.proj.left ⁻¹ᵁ preimageOpen A V)
    (W₀ := E.proj.left ⁻¹ᵁ preimageOpen A (V ⊓ U₀))
    (W₁ := E.proj.left ⁻¹ᵁ preimageOpen A (V ⊓ U₁))
    (W₀₁ := E.proj.left ⁻¹ᵁ preimageOpen A (V ⊓ (U₀ ⊓ U₁)))
    (fun _ hx ↦ preimageOpen_mono A inf_le_left hx) (fun _ hx ↦ preimageOpen_mono A inf_le_left hx)
    (fun x hx ↦ preimageOpen_le_sup A hU V hx)
    (fun x hx ↦ preimageOpen_mono A h₀ hx) (fun x hx ↦ preimageOpen_mono A h₁ hx)
    (fun x hx ↦ ⟨hx.1.1, hx.1.2, hx.2.2⟩)
    (totalRes _ E.proj.left (preimageOpen_mono A inf_le_right) f₀ +
      ∑ j, scaledFunction A (s j) _ (p₀ j))
    (totalRes _ E.proj.left (preimageOpen_mono A inf_le_right) f₁ +
      ∑ j, scaledFunction A (s j) _ (p₁ j)) (by
      have hd := congrArg (totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A h₀₁)) hf
      rw [map_sub, totalRes_totalRes A inf_le_left h₀₁, totalRes_totalRes A inf_le_right h₀₁,
        totalRes_sum A s h₀₁] at hd
      change totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A h₀) (_ + _) =
        totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A h₁) (_ + _)
      rw [map_add, map_add, totalRes_totalRes A inf_le_right h₀,
        totalRes_totalRes A inf_le_right h₁, totalRes_sum A s h₀, totalRes_sum A s h₁]
      simp only [fun j ↦ eq_add_of_sub_eq' (hp j), scaledFunction_add, Finset.sum_add_distrib]
      linear_combination hd)
  have key {U : C.left.Opens} {f : borelFunctions A U}
      (hf : A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U) f)
      (p : Fin n → Γ(F.associatedBundle (FDComod.character k α), U)) :
      A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U)
        (f + ∑ j, scaledFunction A (s j) U (p j)) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using hf
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, add_left_comm, add_comm]
      refine ih.add_twisted ?_
      unfold scaledFunction
      rw [scalarFunctions_eq_toTotal]
      exact (isTwisted_pullFixed_lineFunction A hinj hr _).toTotal_mul _
  refine ⟨g, .of_cover (preimageOpen_mono A inf_le_left) (preimageOpen_mono A inf_le_left)
    (preimageOpen_le_sup A hU V) ?_ ?_, hg₀, hg₁⟩
  · exact (congrArg (E.IsCrossed _ _ _) hg₀).mpr
      (key (hf₀.res (preimageOpen_mono A inf_le_right)) p₀)
  · exact (congrArg (E.IsCrossed _ _ _) hg₁).mpr
      (key (hf₁.res (preimageOpen_mono A inf_le_right)) p₁)

include hinj hr in
/-- **A value can be read on any two charts.** -/
theorem HasClassValue.of_haveSameClass {V₀ V₁ : C.left.Opens} {A : BunUnipotentPoint P C F}
    {l : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁) → k}
    {l' : Γ(F.associatedBundle (FDComod.character k α), V₀ ⊓ V₁) → k} {z : A.borel.algebra}
    (h : HasClassValue (r (AddMonoidAlgebra.single α 1)) a U₀ U₁ l A z) (hU : U₀ ⊔ U₁ = ⊤)
    (h₀ : IsAffineOpen V₀) (h₁ : IsAffineOpen V₁) (hV : V₀ ⊔ V₁ = ⊤)
    (hl : ∀ c c', HaveSameClass c c' → l' c' = l c) :
    HasClassValue (r (AddMonoidAlgebra.single α 1)) a V₀ V₁ l' A z := by
  have hq : (F.associatedBundle (FDComod.character k α)).IsQuasicoherent :=
    SchemeTorsor.isQuasicoherent_associatedBundle F _
  obtain ⟨f₀, f₁, n, c, s, hf₀, hf₁, hf, rfl⟩ := h
  choose c' hc _ using fun j ↦ Scheme.Modules.exists_haveSameClass hU h₀ h₁ hV (c j)
  have hcl (j : Fin n) := hl _ _ (hc j)
  choose p₀ p₁ q₀ q₁ e₁ e₂ e₃ e₄ using hc
  obtain ⟨g, hg, hg₀, hg₁⟩ := exists_isCrossed_add hinj hr A hU hf₀ hf₁ hf e₁
  obtain ⟨g', hg', hg₀', hg₁'⟩ := exists_isCrossed_add hinj hr A hU hf₀ hf₁ hf e₂
  refine ⟨g, g', n, c', s, hg, hg', ?_, by simp only [hcl]⟩
  have key {U : C.left.Opens} {f : borelFunctions A U}
      {p : Fin n → Γ(F.associatedBundle (FDComod.character k α), V₀ ⊓ U)}
      {q : Fin n → Γ(F.associatedBundle (FDComod.character k α), V₁ ⊓ U)}
      (hg : totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (inf_le_left : V₀ ⊓ U ≤ V₀))
          g = totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_right) f +
          ∑ j, scaledFunction A (s j) _ (p j))
      (hg' : totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (inf_le_left : V₁ ⊓ U ≤ V₁))
          g' = totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_right) f +
          ∑ j, scaledFunction A (s j) _ (q j))
      (e : ∀ j, sectionRes _ (inf_le_inf_right U inf_le_left) (p j) -
        sectionRes _ (inf_le_inf_right U inf_le_right) (q j) =
          sectionRes _ (inf_le_left : V₀ ⊓ V₁ ⊓ U ≤ V₀ ⊓ V₁) (c' j)) :
      totalRes _ A.borel.torsor.proj.left
          (preimageOpen_mono A (inf_le_left : V₀ ⊓ V₁ ⊓ U ≤ V₀ ⊓ V₁))
          (totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_left) g -
            totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_right) g') =
        totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_left)
          (∑ j, scaledFunction A (s j) (V₀ ⊓ V₁) (c' j)) := by
    have k₀ : V₀ ⊓ V₁ ⊓ U ≤ V₀ ⊓ U := inf_le_inf_right U inf_le_left
    have k₁ : V₀ ⊓ V₁ ⊓ U ≤ V₁ ⊓ U := inf_le_inf_right U inf_le_right
    have i₀ := congrArg (totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A k₀)) hg
    have i₁ := congrArg (totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A k₁)) hg'
    rw [map_add, totalRes_totalRes A inf_le_left k₀, totalRes_totalRes A inf_le_right k₀,
      totalRes_sum A s k₀] at i₀
    rw [map_add, totalRes_totalRes A inf_le_left k₁, totalRes_totalRes A inf_le_right k₁,
      totalRes_sum A s k₁] at i₁
    rw [map_sub, totalRes_totalRes A inf_le_left inf_le_left,
      totalRes_totalRes A inf_le_right inf_le_left, totalRes_sum A s inf_le_left, i₀, i₁]
    simp only [fun j ↦ eq_add_of_sub_eq' (e j), scaledFunction_add, Finset.sum_add_distrib]
    ring
  exact overSections_ext₂ (W₀ := A.borel.torsor.proj.left ⁻¹ᵁ preimageOpen A (V₀ ⊓ V₁ ⊓ U₀))
    (W₁ := A.borel.torsor.proj.left ⁻¹ᵁ preimageOpen A (V₀ ⊓ V₁ ⊓ U₁))
    (fun _ hx ↦ preimageOpen_mono A inf_le_left hx) (fun _ hx ↦ preimageOpen_mono A inf_le_left hx)
    (fun x hx ↦ preimageOpen_le_sup A hU _ hx) (key hg₀ hg₀' e₃) (key hg₁ hg₁' e₄)

end Values

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) {P : Pinning k H X}
  {U₀ U₁ V₀ V₁ : C.left.Opens} {t : Γ(Scheme.canonicalBundle C.hom, U₀ ⊓ U₁) → k}

include hG in
/-- Characters on two charts are characters on two others with a trace of the same values. -/
private theorem IsCharacterOn.of_haveSameClass {F : SchemeTorsor P.toBorelTorus.torusGroup C}
    {f : ∀ α : P.simpleRoots,
      F.associatedBundle (FDComod.character k α.1) ⟶ Scheme.canonicalBundle C.hom}
    {χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
    (hχ : IsCharacterOn P f χ U₀ U₁ t) (hU : U₀ ⊔ U₁ = ⊤)
    {t' : Γ(Scheme.canonicalBundle C.hom, V₀ ⊓ V₁) → k} (ht' : IsCechTrace V₀ V₁ t')
    (hl : ∀ c c', HaveSameClass c c' → t' c' = t c) : IsCharacterOn P f χ V₀ V₁ t' := by
  classical
  obtain ⟨deg, hA, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.toBorelTorus.exists_torusRetraction hinj hA
  obtain ⟨s, hs, hsum⟩ := hχ
  refine ⟨s, fun α ↦ ?_, hsum⟩
  obtain ⟨ξ, a, ha, hval⟩ := hs α
  obtain rfl : ξ = r (AddMonoidAlgebra.single α.1 1) := hinj <| by
    rw [hr]
    refine (congrArg (Algebra.TensorProduct.map _ _) ha.comul_character).trans ?_
    exact congrArg₂ (· ⊗ₜ ·) ha.torusRestriction_character (ha.radicalRestriction_character hA)
  exact ⟨_, a, ha, fun A ↦ (hval A).of_haveSameClass hinj hr hU ht'.isAffineOpen₀
    ht'.isAffineOpen₁ ht'.sup_eq_top fun c c' hc ↦ hl _ _ (hc.map (f α))⟩

include hG in
/-- **Characters of maps `L_α → ω` can be read on any two charts**, all with one trace. -/
theorem IsCechTrace.exists_forall_isCharacterOn_iff (P : Pinning k H X) (ht : IsCechTrace U₀ U₁ t)
    (h₀ : IsAffineOpen V₀) (h₁ : IsAffineOpen V₁) (h : V₀ ⊔ V₁ = ⊤) :
    ∃ t', IsCechTrace V₀ V₁ t' ∧ ∀ {F : SchemeTorsor P.toBorelTorus.torusGroup C}
      (f : ∀ α : P.simpleRoots,
        F.associatedBundle (FDComod.character k α.1) ⟶ Scheme.canonicalBundle C.hom)
      (χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
        (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory),
      IsCharacterOn P f χ U₀ U₁ t ↔ IsCharacterOn P f χ V₀ V₁ t' :=
  let ⟨t', ht', hl⟩ := ht.exists_forall_eq h₀ h₁ h
  ⟨t', ht', fun _ _ ↦ ⟨fun hχ ↦ hχ.of_haveSameClass hG ht.sup_eq_top ht' hl, fun hχ ↦
    hχ.of_haveSameClass hG h ht fun c c' hc ↦ (hl c' c hc.symm).symm⟩⟩

include hG in
/-- The character of maps `L_α → ω` can be read on any two charts. -/
theorem IsCharacterOf.exists_isCharacterOn {F : SchemeTorsor P.toBorelTorus.torusGroup C}
    {f : ∀ α : P.simpleRoots,
      F.associatedBundle (FDComod.character k α.1) ⟶ Scheme.canonicalBundle C.hom}
    {χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
    (hχ : IsCharacterOf P f χ) (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (h : U₀ ⊔ U₁ = ⊤) :
    ∃ t, IsCechTrace U₀ U₁ t ∧ IsCharacterOn P f χ U₀ U₁ t :=
  let ⟨_, _, _, ht, hχ⟩ := hχ
  let ⟨t, ht, h⟩ := ht.exists_forall_isCharacterOn_iff hG P h₀ h₁ h
  ⟨t, ht, (h f χ).1 hχ⟩

end LanglandsStatement
