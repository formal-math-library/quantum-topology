import Canon.FoamCategories.Webster.Proofs.CupFirst.BesideProjective
import Canon.Lemmas.FurtherNotions.Proofs.WebsterTrace.BesideSpan

/-!
# The bimodule of a cup at the first place is free over the algebra above

The bimodule of a cup at the first place is the module of the box with the algebra above as
coefficients: a relation between multiples of classes of the box comes from one in its module.

## Main results

* `FurtherNotions.WebsterTrace.sum_apply_smul_eq_zero`: this, for linear forms on the module.
-/

noncomputable section

universe u v

namespace FurtherNotions.WebsterTrace

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.KLR (leftPart rightPart)
open Canon.Stendhal (RedAlgebra redUnit redCount Triple extParams colours toSeq_mul_redUnit
  redUnit_mul_toSeq)
open FloerLinks.Webster hiding leftPart
open FloerLinks.Webster.Stendhal
open FloerLinks.Webster.RedKLR FloerLinks.Webster.CupFirst
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

section Free

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  [Fact (IsParameterPolynomials C Q)] (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q)

omit [Fintype I] in
/-- **Diagrams of the box beside the others go to zero only if they are killed in one of the
parts.** -/
theorem map_mkQ_eq_zero_of_frontClass (hmod : HasCapModules C Q D w lamPlus 0 ν) {ι : Type*}
    (T : Finset ι) (W : Triple μ l) (z : Triple g 2)
    (x : ι → RedAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g)
    (b : ι → RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ)
    (h : frontClass C Q D w lamPlus ν (belowValue C Q w lamPlus hν hg hQ
      (∑ i ∈ T, boxJoin 0 lamPlus hQ.toOther μ g ((x i * Canon.KLR.e _ z.toSeq) ⊗ₜ
        (redUnit hQ.toOther _ μ * b i * Canon.KLR.e _ W.toSeq)))) = 0) :
    TensorProduct.map
      ((boxKilledColours hQ.toOther lamPlus 0 g (boxSubmodule C Q D w lamPlus hg hQ)).map
        (embedIso hQ.toOther g (redValue_boxColour 0 lamPlus)).toLinearMap).mkQ
      ((restKilled hQ.toOther lamPlus 0 μ).map
        (embedIso hQ.toOther μ (redValue_restColour 0 lamPlus)).toLinearMap).mkQ
      (∑ i ∈ T, embedIso hQ.toOther g (redValue_boxColour 0 lamPlus)
          (x i * Canon.KLR.e _ z.toSeq) ⊗ₜ[k]
        embedIso hQ.toOther μ (redValue_restColour 0 lamPlus)
          (redUnit hQ.toOther _ μ * b i * Canon.KLR.e _ W.toSeq)) = 0 := by
  set σ := embedIso hQ.toOther g (redValue_boxColour (0 : Fin (l + 1)) lamPlus) with hσ
  set ρ := embedIso hQ.toOther μ (redValue_restColour (0 : Fin (l + 1)) lamPlus) with hρ
  set φ := Canon.KLR.weightCast (extParams hQ.toOther lamPlus)
    (embedContent_add (0 : Fin (l + 1)) μ g) with hφ
  set u' := redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ with hu'
  have huu' : u' * u' = u' := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have hs := toSeq_insertBox (j := (0 : Fin (l + 1))) rfl W z
  let s : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
      embedContent (restColour (0 : Fin (l + 1))) μ l) :=
    ⟨(insertBox W 0 z).toSeq.1, by rw [embedContent_add]; exact (insertBox W 0 z).toSeq.2⟩
  have hp := leftPart_rightPart_replicate (embedSeq (boxColour (0 : Fin (l + 1))) g z).1
    (embedSeq (restColour (0 : Fin (l + 1))) μ W).1
  rw [← hs] at hp
  let f₀ : Canon.KLR.Shuffle _ _ s :=
    ⟨List.replicate (embedSeq (boxColour (0 : Fin (l + 1))) g z).1.length true ++
      List.replicate (embedSeq (restColour (0 : Fin (l + 1))) μ W).1.length false, by
    rw [← s.length_eq, show s.1 = _ from hs, List.length_append, List.length_append,
      List.length_replicate, List.length_replicate],
    by rw [show s.1 = (insertBox W 0 z).toSeq.1 from rfl, hp.1]
       exact (embedSeq (boxColour (0 : Fin (l + 1))) g z).2⟩
  have hleft : f₀.leftSeq = embedSeq (boxColour (0 : Fin (l + 1))) g z := Canon.KLR.Seq.ext hp.1
  have hright : f₀.rightSeq = embedSeq (restColour (0 : Fin (l + 1))) μ W := Canon.KLR.Seq.ext hp.2
  have he : Canon.KLR.e (extParams hQ.toOther lamPlus) f₀.leftSeq ⊗ₜ[k]
      Canon.KLR.e (extParams hQ.toOther lamPlus) f₀.rightSeq =
        σ (Canon.KLR.e _ z.toSeq) ⊗ₜ[k] ρ (Canon.KLR.e _ W.toSeq) := by
    rw [hleft, hright, embedSeq, embedSeq, hσ, hρ, embedIso_e, embedIso_e]
  have hes : φ (Canon.KLR.e (extParams hQ.toOther lamPlus) s) =
      Canon.KLR.e _ (insertBox W 0 z).toSeq := Canon.KLR.weightCast_e _ _ _
  have hcross : Canon.KLR.crossingWord (extParams hQ.toOther lamPlus)
      (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
        embedContent (restColour (0 : Fin (l + 1))) μ l) (Canon.KLR.shuffleLetters 0 f₀.1) = 1 := by
    rw [show f₀.1 = _ from rfl, Canon.KLR.shuffleLetters_replicate_append_replicate]
    rfl
  have hfree := (mem_juxtaposeKilled_single_shuffle
    (X := (boxKilledColours hQ.toOther lamPlus (0 : Fin (l + 1)) g
      (boxSubmodule C Q D w lamPlus hg hQ)).map σ.toLinearMap)
    (Y := (restKilled hQ.toOther lamPlus (0 : Fin (l + 1)) μ).map ρ.toLinearMap)
    (fun x hx a => by
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨a, rfl⟩ := σ.surjective a
      exact ⟨x * a, mul_mem_boxKilledColours hx a, map_mul σ _ _⟩)
    (fun x hx a => by
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨a, rfl⟩ := ρ.surjective a
      exact ⟨x * a, one_mul x ▸ mul_mul_mem_restKilled hx 1 a, map_mul ρ _ _⟩) f₀
    (∑ i ∈ T, σ (x i) ⊗ₜ[k] ρ (u' * b i))).1 ?_
  · rw [he, Finset.sum_mul] at hfree
    simp only [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul σ, ← map_mul ρ] at hfree
    exact hfree
  set r := φ.symm (∑ i ∈ T, boxJoin 0 lamPlus hQ.toOther μ g ((x i * Canon.KLR.e _ z.toSeq) ⊗ₜ
        (u' * b i * Canon.KLR.e _ W.toSeq))) with hr
  have hsplit : ∀ i, boxJoin 0 lamPlus hQ.toOther μ g ((x i * Canon.KLR.e _ z.toSeq) ⊗ₜ
        (u' * b i * Canon.KLR.e _ W.toSeq)) * Canon.KLR.e _ (insertBox W 0 z).toSeq =
      boxJoin 0 lamPlus hQ.toOther μ g ((x i * Canon.KLR.e _ z.toSeq) ⊗ₜ
        (u' * b i * Canon.KLR.e _ W.toSeq)) := fun i => by
    rw [← boxJoin_e (P := hQ.toOther) lamPlus (j := (0 : Fin (l + 1))) rfl, ← boxJoin_mul_tmul,
      mul_assoc (x i), mul_assoc (u' * b i), Canon.KLR.e_mul_self, Canon.KLR.e_mul_self]
  have htop : φ (restTop lamPlus μ g hQ) = boxJoin 0 lamPlus hQ.toOther μ g (1 ⊗ₜ u') := by
    rw [boxJoin_tmul, map_one]
  have hre : restTop lamPlus μ g hQ * r * Canon.KLR.e _ s = r := by
    apply φ.injective
    rw [map_mul φ, map_mul φ, hes, htop, hr, AlgEquiv.apply_symm_apply, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← boxJoin_mul_tmul, one_mul, ← mul_assoc, ← mul_assoc, huu', hsplit]
  have h1 := (frontClass_eq_zero_iff (S := insertBox W 0 z) (s := s) hν hg hQ hmod rfl r).1 (by
    rw [hre, hr, AlgEquiv.apply_symm_apply]; exact h)
  rw [hre] at h1
  refine (congrArg (· ∈ juxtaposedKilled hQ.toOther lamPlus (0 : Fin (l + 1)) μ g _) ?_).mp h1
  apply φ.injective
  rw [hcross, one_mul, map_mul φ, hes, hr, AlgEquiv.apply_symm_apply, he, Finset.sum_mul, map_sum,
    map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul σ, ← map_mul ρ, hσ, hρ, hφ, ← boxJoin_tmul,
    hsplit]

end Free

section Independent

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  [Fact (IsParameterPolynomials C Q)] (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q)

omit [Fintype I] in
/-- Pairs killed in one part go to zero under a linear form on the module of the box and the map to
the algebra above. -/
theorem sum_smul_topValue_eq_zero {ι : Type*} (T : Finset ι)
    (f : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₗ[k] k)
    (hf : ∀ y ∈ Submodule.span
      (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
      (killed C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) :
        Set (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))),
      f y = 0)
    (x : ι → RedAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g)
    (b : ι → RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ)
    (h : TensorProduct.map
      ((boxKilledColours hQ.toOther lamPlus 0 g (boxSubmodule C Q D w lamPlus hg hQ)).map
        (embedIso hQ.toOther g (redValue_boxColour 0 lamPlus)).toLinearMap).mkQ
      ((restKilled hQ.toOther lamPlus 0 μ).map
        (embedIso hQ.toOther μ (redValue_restColour 0 lamPlus)).toLinearMap).mkQ
      (∑ i ∈ T, embedIso hQ.toOther g (redValue_boxColour 0 lamPlus) (x i) ⊗ₜ[k]
        embedIso hQ.toOther μ (redValue_restColour 0 lamPlus) (b i)) = 0) :
    ∑ i ∈ T, f (TensorProductAlgebra.flip Q (capPair lamPlus 0)
        (boxBlockClass C Q w lamPlus hg hQ (x i))) • topValue Q lamPlus hν hQ (b i) = 0 := by
  set σ := embedIso hQ.toOther g (redValue_boxColour (0 : Fin (l + 1)) lamPlus)
  set ρ := embedIso hQ.toOther μ (redValue_restColour (0 : Fin (l + 1)) lamPlus)
  set R := boxSubmodule C Q D w lamPlus (j := (0 : Fin (l + 1))) hg hQ
  set F : RedAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g →ₗ[k] k :=
    f ∘ₗ (TensorProductAlgebra.flip Q (capPair lamPlus 0)) ∘ₗ
      boxBlockClass C Q w lamPlus hg hQ with hF
  set L₁ := Submodule.liftQ ((boxKilledColours hQ.toOther lamPlus (0 : Fin (l + 1)) g R).map
    σ.toLinearMap) (F ∘ₗ σ.symm.toLinearMap) (by
      rintro _ ⟨z, hz, rfl⟩
      show F (σ.symm (σ z)) = 0
      rw [AlgEquiv.symm_apply_apply]
      have h1 := mem_boxKilledColours.1 hz 1
      rw [mul_one] at h1
      exact hf _ h1) with hL₁
  set f' : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ →ₗ[k]
      Canon.TensorProductAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ :=
    (Canon.TensorProductAlgebra.ofStendhal _ _ _).toLinearMap ∘ₗ cornerValue hQ.toOther _ μ with hf'
  set L₂ := Submodule.liftQ ((restKilled hQ.toOther lamPlus (0 : Fin (l + 1)) μ).map
    ρ.toLinearMap) (f' ∘ₗ ρ.symm.toLinearMap) (by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨p, hp, p', hp', rfl⟩ := Submodule.mem_sup.1 hz
      show f' (ρ.symm (ρ (p + p'))) = 0
      rw [AlgEquiv.symm_apply_apply, hf']
      show Canon.TensorProductAlgebra.ofStendhal _ _ _ (cornerValue hQ.toOther _ μ (p + p')) = 0
      rw [map_add, map_add, ofStendhal_cornerValue, ofStendhal_cornerValue,
        Canon.Stendhal.cornerMap_eq_zero_of_mem_blackFirst hp,
        Canon.Stendhal.cornerMap_eq_zero_of_mem_redIdeal hp', add_zero]) with hL₂
  set τ := (TensorProductAlgebra.otherEquiv hQ (lamPlus ∘ gapSkip (0 : Fin (l + 1)))
    hν).symm.toAlgHom.toLinearMap with hτ
  have h2 := congrArg (fun y => τ (TensorProduct.lid k _ (TensorProduct.map L₁ L₂ y))) h
  simp only [map_zero, map_sum] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ = τ (TensorProduct.lid k _ (F (σ.symm (σ (x i))) ⊗ₜ[k] f' (ρ.symm (ρ (b i)))))
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, TensorProduct.lid_tmul, map_smul]
  rfl

end Independent

section Free

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] in
/-- **The cup at the first place is free over the algebra above it**: a relation between multiples
of classes of the box comes from one in the module of the box. -/
theorem sum_apply_smul_eq_zero (hmod : HasCapModules C Q D w lamPlus 0 ν) {ι : Type*}
    (T : Finset ι)
    (f : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₗ[k] k)
    (hf : ∀ y ∈ Submodule.span
      (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
      (killed C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) :
        Set (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))),
      f y = 0)
    (p : ι → Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
    (β : ι → TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (h : ∑ i ∈ T, β i • boxPr C Q D w lamPlus ν (boxClass C Q D w lamPlus (p i)) = 0) :
    ∑ i ∈ T, f (p i) • β i = 0 := by
  have hQ : IsParameterPolynomials C Q := Fact.out
  set μ := Multiset.toFinsupp ν
  set g := Multiset.toFinsupp (capContent C w lamPlus (0 : Fin (l + 1)))
  have hν : Finsupp.toMultiset μ = ν := Multiset.toFinsupp_toMultiset ν
  have hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)) :=
    Multiset.toFinsupp_toMultiset _
  choose b hb using fun i => topValue_surjective (ls := lamPlus) hν hQ (β i)
  choose x hxu hx using fun i => exists_boxBlockClass_eq (L := lamPlus) hg hQ
    (TensorProductAlgebra.flip Q (capPair lamPlus 0) (p i))
  set u := redUnit hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g with hu
  set u' := redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ with hu'
  have huu : u * u = u := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have hxu' : ∀ i, x i * u = x i := fun i => by
    conv_lhs => rw [← hxu i, mul_assoc, huu]
    exact hxu i
  have hterm : ∀ i, β i • boxPr C Q D w lamPlus ν (boxClass C Q D w lamPlus (p i)) =
      cupClass C Q D w lamPlus ν (belowValue C Q w lamPlus hν hg hQ
        (boxJoin 0 lamPlus hQ.toOther μ g ((u * x i * u) ⊗ₜ (u' * b i * u')))) := fun i => by
    rw [boxPr_boxClass, ← hb i, belowValue_boxJoin hν hg hQ, ← restBelow_mul_boxBelow, hx]
    exact tmul_one_smul_frontClass (D := D) hν hg hQ (b i) _
  simp only [hterm] at h
  have hzw : ∀ (W : Triple μ l) (z : Triple g 2), frontClass C Q D w lamPlus ν
      (belowValue C Q w lamPlus hν hg hQ
        (∑ i ∈ T, boxJoin 0 lamPlus hQ.toOther μ g ((x i * Canon.KLR.e _ z.toSeq) ⊗ₜ
          (u' * b i * Canon.KLR.e _ W.toSeq)))) = 0 := fun W z => by
    have h1 := congrArg (fun m => MulOpposite.op (toBelow C Q w lamPlus 0 hν hg hQ
      (Canon.StendhalAlgebra.e _ _ (insertBox W 0 z))) • m) h
    simp only [smul_zero, Finset.smul_sum, ← cupClass_mul] at h1
    refine (show cupClass C Q D w lamPlus ν _ = 0 from ?_)
    rw [map_sum, map_sum, ← h1]
    refine Finset.sum_congr rfl fun i _ => congrArg (cupClass C Q D w lamPlus ν) ?_
    rw [← belowValue_mul_e, ← boxJoin_e (P := hQ.toOther) lamPlus (j := (0 : Fin (l + 1))) rfl,
      ← boxJoin_mul_tmul, hxu i, mul_assoc (u' * b i) u', hu', redUnit_mul_toSeq]
  have hmk := fun W z => map_mkQ_eq_zero_of_frontClass hν hg hQ hmod T W z x b (by
    rw [← hu']
    exact hzw W z)
  have hval := fun W z => sum_smul_topValue_eq_zero (D := D) (w := w) hν hg hQ T f hf _ _ (hmk W z)
  have hz : ∀ i, f (p i) = ∑ z : Triple g 2, f (TensorProductAlgebra.flip Q (capPair lamPlus 0)
      (boxBlockClass C Q w lamPlus hg hQ (x i * Canon.KLR.e _ z.toSeq))) := fun i => by
    rw [← map_sum f, ← map_sum (TensorProductAlgebra.flip Q (capPair lamPlus 0)),
      ← map_sum (boxBlockClass C Q w lamPlus hg hQ), ← Finset.mul_sum]
    rw [show ∑ z : Triple g 2, Canon.KLR.e _ z.toSeq = u from rfl, hxu', hx,
      TensorProductAlgebra.flip_flip]
  have hW : ∀ i, β i = ∑ W : Triple μ l,
      topValue Q lamPlus hν hQ (u' * b i * Canon.KLR.e _ W.toSeq) := fun i => by
    rw [← map_sum, ← Finset.mul_sum, ← hb i]
    exact (congrArg (fun v => (TensorProductAlgebra.otherEquiv hQ _ hν).symm
      (Canon.TensorProductAlgebra.ofStendhal _ _ _ v)) (cornerValue_redUnit_mul_mul (b i))).symm
  calc ∑ i ∈ T, f (p i) • β i
      = ∑ i ∈ T, ∑ z : Triple g 2, ∑ W : Triple μ l,
          f (TensorProductAlgebra.flip Q (capPair lamPlus 0)
            (boxBlockClass C Q w lamPlus hg hQ (x i * Canon.KLR.e _ z.toSeq))) •
            topValue Q lamPlus hν hQ (u' * b i * Canon.KLR.e _ W.toSeq) :=
        Finset.sum_congr rfl fun i _ => by rw [hz i, hW i, Finset.sum_smul_sum]
    _ = ∑ z : Triple g 2, ∑ W : Triple μ l, ∑ i ∈ T,
          f (TensorProductAlgebra.flip Q (capPair lamPlus 0)
            (boxBlockClass C Q w lamPlus hg hQ (x i * Canon.KLR.e _ z.toSeq))) •
            topValue Q lamPlus hν hQ (u' * b i * Canon.KLR.e _ W.toSeq) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun W _ => hval W z

end Free

end FurtherNotions.WebsterTrace

end
