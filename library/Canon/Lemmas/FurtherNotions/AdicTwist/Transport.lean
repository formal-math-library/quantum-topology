/-
Maps of quasi-bialgebras for a completed tensor product, and their twists.
-/
import Canon.Hopf.TwistedQuasiBialgebra
import Canon.Lemmas.Hopf.AdicTensor

/-!
# Maps of quasi-bialgebras for a completed tensor product

Let `I` be an ideal of a commutative ring `k`. The completed tensor product `f ⊗̂ g` of algebra
maps with values in completions is natural (`FurtherNotions.AdicTwist.tensorMap_map`). It follows that
the operations `Δ ⊗̂ id` and `id ⊗̂ Δ` are natural for algebra maps that preserve `Δ`, and that maps
of quasi-bialgebras for the `I`-adically completed tensor product carry twists to twists
(`FurtherNotions.AdicTwist.isTwistedBy_map`).
-/

open scoped TensorProduct

open AdicAlgebra Hopf

namespace FurtherNotions.AdicTwist

noncomputable section

variable {k : Type*} [CommRing k] {I : Ideal k}

section Naturality

/-- The maps of completions induced by algebra maps compose. -/
theorem map_map {S T U : Type*} [Ring S] [Algebra k S] [Ring T] [Algebra k T] [Ring U]
    [Algebra k U] (g : T →ₐ[k] U) (f : S →ₐ[k] T) (x : completion I S) :
    map I g (map I f x) = map I (g.comp f) x := by
  rw [map_comp, AlgHom.comp_apply]

variable {A B A' B' C D C' D' : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring A']
  [Algebra k A'] [Ring B'] [Algebra k B'] [Ring C] [Algebra k C] [Ring D] [Algebra k D] [Ring C']
  [Algebra k C'] [Ring D'] [Algebra k D']

/-- The completed tensor product of two algebra maps is natural: if `F' ∘ a = c ∘ F` and
`G' ∘ b = d ∘ G`, then `(F' ⊗̂ G') ∘ (a ⊗ b) = (c ⊗ d) ∘ (F ⊗̂ G)`. -/
theorem tensorMap_map (F : A →ₐ[k] completion I C) (G : B →ₐ[k] completion I D)
    (F' : A' →ₐ[k] completion I C') (G' : B' →ₐ[k] completion I D') (a : A →ₐ[k] A')
    (b : B →ₐ[k] B') (c : C →ₐ[k] C') (d : D →ₐ[k] D') (hF : ∀ x, F' (a x) = map I c (F x))
    (hG : ∀ x, G' (b x) = map I d (G x)) (x : completion I (A ⊗[k] B)) :
    tensorMap I F' G' (map I (Algebra.TensorProduct.map a b) x) =
      map I (Algebra.TensorProduct.map c d) (tensorMap I F G x) := by
  have h : (tensorMap I F' G').comp (map I (Algebra.TensorProduct.map a b)) =
      (map I (Algebra.TensorProduct.map c d)).comp (tensorMap I F G) := by
    refine algHom_ext_of_tmul I
      (fun x n h => tensorMap_apply_eq_zero I F' G' (map I (Algebra.TensorProduct.map a b) x) n
        (map_apply_eq_zero I (Algebra.TensorProduct.map a b) x n h))
      (fun x n h => map_apply_eq_zero I (Algebra.TensorProduct.map c d) (tensorMap I F G x) n
        (tensorMap_apply_eq_zero I F G x n h))
      (fun s => ?_) fun t => ?_
    · have h₁ : (Algebra.TensorProduct.includeLeft : C' →ₐ[k] C' ⊗[k] D').comp c =
          (Algebra.TensorProduct.map c d).comp Algebra.TensorProduct.includeLeft :=
        AlgHom.ext fun y => by simp
      calc tensorMap I F' G' (map I (Algebra.TensorProduct.map a b) (of I _ (s ⊗ₜ[k] 1)))
          = map I Algebra.TensorProduct.includeLeft (map I c (F s)) := by
            rw [map_of, Algebra.TensorProduct.map_tmul, tensorMap_of_tmul, hF, map_one, map_one,
              map_one, mul_one]
        _ = map I (Algebra.TensorProduct.map c d)
              (map I Algebra.TensorProduct.includeLeft (F s)) := by
            rw [map_map, map_map, h₁]
        _ = map I (Algebra.TensorProduct.map c d) (tensorMap I F G (of I _ (s ⊗ₜ[k] 1))) := by
            rw [tensorMap_of_tmul, map_one, map_one, mul_one]
    · have h₂ : (Algebra.TensorProduct.includeRight : D' →ₐ[k] C' ⊗[k] D').comp d =
          (Algebra.TensorProduct.map c d).comp Algebra.TensorProduct.includeRight :=
        AlgHom.ext fun y => by simp
      calc tensorMap I F' G' (map I (Algebra.TensorProduct.map a b) (of I _ (1 ⊗ₜ[k] t)))
          = map I Algebra.TensorProduct.includeRight (map I d (G t)) := by
            rw [map_of, Algebra.TensorProduct.map_tmul, tensorMap_of_tmul, hG, map_one, map_one,
              map_one, one_mul]
        _ = map I (Algebra.TensorProduct.map c d)
              (map I Algebra.TensorProduct.includeRight (G t)) := by
            rw [map_map, map_map, h₂]
        _ = map I (Algebra.TensorProduct.map c d) (tensorMap I F G (of I _ (1 ⊗ₜ[k] t))) := by
            rw [tensorMap_of_tmul, map_one, map_one, one_mul]
  exact AlgHom.congr_fun h x

end Naturality

section Legs

variable {H H' : Type*} [Ring H] [Algebra k H] [Ring H'] [Algebra k H']
  {Δ : H →ₐ[k] completion I (H ⊗[k] H)} {Δ' : H' →ₐ[k] completion I (H' ⊗[k] H')} {f : H →ₐ[k] H'}
  (hΔ : ∀ x, Δ' (f x) = map I (Algebra.TensorProduct.map f f) (Δ x))

include hΔ

/-- The map `Δ ⊗̂ id` is natural for algebra maps that preserve `Δ`. -/
theorem comulLeft_map (x : completion I (H ⊗[k] H)) :
    comulLeft I Δ' (map I (Algebra.TensorProduct.map f f) x) =
      map I (Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f) (comulLeft I Δ x) :=
  tensorMap_map Δ (of I H) Δ' (of I H') f f (Algebra.TensorProduct.map f f) f hΔ
    (fun x => (map_of I f x).symm) x

/-- The map `id ⊗̂ Δ` is natural for algebra maps that preserve `Δ`. -/
theorem comulRight_map {A A' : Type*} [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
    (g : A →ₐ[k] A') (x : completion I (A ⊗[k] H)) :
    comulRight I A' Δ' (map I (Algebra.TensorProduct.map g f) x) =
      map I (Algebra.TensorProduct.map (Algebra.TensorProduct.map g f) f) (comulRight I A Δ x) := by
  have h : (Algebra.TensorProduct.assoc k k k A' H' H').symm.toAlgHom.comp
      (Algebra.TensorProduct.map g (Algebra.TensorProduct.map f f)) =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map g f) f).comp
        (Algebra.TensorProduct.assoc k k k A H H).symm.toAlgHom :=
    AlgHom.ext fun y => (map_map_assoc_symm g f f y).symm
  rw [comulRight, comulRight, AlgHom.comp_apply, AlgHom.comp_apply,
    tensorMap_map (of I A) Δ (of I A') Δ' g f g (Algebra.TensorProduct.map f f)
      (fun x => (map_of I g x).symm) hΔ x, map_map, map_map, h]

end Legs

section Twist

/-- The map `x ↦ x ⊗̂ 1` is natural. -/
theorem tensorOne_map {H H' : Type*} [Ring H] [Algebra k H] [Ring H'] [Algebra k H']
    (f : H →ₐ[k] H') (x : completion I (H ⊗[k] H)) :
    tensorOne I H' (map I (Algebra.TensorProduct.map f f) x) =
      map I (Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f) (tensorOne I H x) := by
  rw [tensorOne, tensorOne, map_map, map_map]
  exact congrArg (fun u => map I u x) (AlgHom.ext fun y => by simp)

/-- The map `x ↦ 1 ⊗̂ x` is natural. -/
theorem oneTensor_map {H H' : Type*} [Ring H] [Algebra k H] [Ring H'] [Algebra k H']
    (f : H →ₐ[k] H') (x : completion I (H ⊗[k] H)) :
    oneTensor I H' (map I (Algebra.TensorProduct.map f f) x) =
      map I (Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f) (oneTensor I H x) := by
  have h : (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H' →ₐ[k] H' ⊗[k] H')
        (AlgHom.id k H')).comp (Algebra.TensorProduct.map f f) =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f).comp
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H)) := by
    ext y <;> simp
  rw [oneTensor, oneTensor, map_map, map_map, h]

variable {H H' : Type*} [Ring H] [Algebra k H] [Ring H'] [Algebra k H']
  {Q : AdicQuasiBialgebra I H} {Q' : AdicQuasiBialgebra I H'} {f : H →ₐ[k] H'}

/-- A multiplicative map preserves products of five factors. -/
theorem map_mul₅ {S T : Type*} [Ring S] [Algebra k S] [Ring T] [Algebra k T] (F : S →ₐ[k] T)
    (a b c d e : S) : F (a * b * c * d * e) = F a * F b * F c * F d * F e := by
  simp only [map_mul]

/-- An algebra map that preserves the counits carries the application of the counit to the first
leg to the application of the counit to the first leg. -/
theorem counit_left_map {ε : H →ₐ[k] k} {ε' : H' →ₐ[k] k} (hε : ∀ x, ε' (f x) = ε x)
    (x : completion I (H ⊗[k] H)) :
    map I ((Algebra.TensorProduct.lid k H').toAlgHom.comp
      (Algebra.TensorProduct.map ε' (AlgHom.id k H'))) (map I (Algebra.TensorProduct.map f f) x) =
    map I f (map I ((Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id k H))) x) := by
  have h : ((Algebra.TensorProduct.lid k H').toAlgHom.comp (Algebra.TensorProduct.map ε'
      (AlgHom.id k H'))).comp (Algebra.TensorProduct.map f f) =
    f.comp ((Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id k H))) := by
    ext y <;> simp [hε]
  rw [map_map, map_map, h]

/-- An algebra map that preserves the counits carries the application of the counit to the last
leg to the application of the counit to the last leg. -/
theorem counit_right_map {ε : H →ₐ[k] k} {ε' : H' →ₐ[k] k} (hε : ∀ x, ε' (f x) = ε x)
    (x : completion I (H ⊗[k] H)) :
    map I ((Algebra.TensorProduct.rid k k H').toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H') ε')) (map I (Algebra.TensorProduct.map f f) x) =
    map I f (map I ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) ε)) x) := by
  have h : ((Algebra.TensorProduct.rid k k H').toAlgHom.comp (Algebra.TensorProduct.map
      (AlgHom.id k H') ε')).comp (Algebra.TensorProduct.map f f) =
    f.comp ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) ε)) := by
    ext y <;> simp [hε]
  rw [map_map, map_map, h]

/-- **Twists are natural.** Let `f : H → H'` be an algebra map that preserves the comultiplication
and the associator of quasi-bialgebras `Q` and `Q'` for the completed tensor product. Then `f`
preserves the comultiplication and the associator of the twists of `Q` by `J` and of `Q'` by
`(f ⊗ f)(J)`. -/
theorem isTwistedBy_map
    (hΔ : ∀ x, Q'.comul (f x) = map I (Algebra.TensorProduct.map f f) (Q.comul x))
    (hΦ : map I (Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f) Q.associator.val =
      Q'.associator.val)
    {J : (completion I (H ⊗[k] H))ˣ} {Δ₁ : H →ₐ[k] completion I (H ⊗[k] H)}
    {Φ₁ : completion I ((H ⊗[k] H) ⊗[k] H)} (h : Q.IsTwistedBy J Δ₁ Φ₁)
    {Δ₁' : H' →ₐ[k] completion I (H' ⊗[k] H')} {Φ₁' : completion I ((H' ⊗[k] H') ⊗[k] H')}
    (h' : Q'.IsTwistedBy (Units.map (map I (Algebra.TensorProduct.map f f)).toMonoidHom J)
      Δ₁' Φ₁') :
    (∀ x, Δ₁' (f x) = map I (Algebra.TensorProduct.map f f) (Δ₁ x)) ∧
      map I (Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f) Φ₁ = Φ₁' := by
  constructor
  · intro x
    rw [h'.comul, h.comul, hΔ, map_mul, map_mul]
    rfl
  · have e₁ := comulLeft_map (Δ := Q.comul) (Δ' := Q'.comul) hΔ J.val
    have e₂ := comulRight_map (Δ := Q.comul) (Δ' := Q'.comul) hΔ f J⁻¹.val
    have e₃ := oneTensor_map f J⁻¹.val
    have e₄ := tensorOne_map f J.val
    rw [h.associator, h'.associator]
    refine (map_mul₅ _ _ _ _ _ _).trans ?_
    exact (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) e₃ e₂)
      hΦ.symm) e₁) e₄).symm

end Twist

end

end FurtherNotions.AdicTwist
