import Canon.Lemmas.Knot.ConnectedSumAssoc

/-!
# Groups of classes of knots under the connected sum

A relation on the knots in `ℝ³` that holds between isotopic knots and is compatible with
connected sums makes the connected sum an operation on its classes, which is commutative and
associative with the class of the trivial knot as unit, because the connected sum of knots is so
up to isotopy.  If moreover every knot has an inverse up to the relation, the classes form an
abelian group.

* `Knot.exists_commGroup_quot`: the abelian group of the classes of knots for such a relation.
-/

open scoped Manifold

namespace Knot

/-- **The group of the classes of knots for a congruence with inverses.**  Let `R` be a relation
on knots in `ℝ³` that holds between isotopic knots, is compatible with connected sums, and for
which every knot has a connected sum with another knot that is related to the trivial knot.
Then the classes of knots for `R` form an abelian group whose unit is the class of the trivial
knot and in which the product of the classes of two knots is the class of each of their
connected sums. -/
theorem exists_commGroup_quot
    {R : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 →
      Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → Prop}
    (hiso : ∀ K K', K.IsotopicB K' → R K K')
    (hsum : ∀ K₁ K₂ K K₁' K₂' K', R K₁ K₁' → R K₂ K₂' → IsConnectedSum K₁ K₂ K →
      IsConnectedSum K₁' K₂' K' → R K K')
    (hinv : ∀ K, ∃ K' K'', IsConnectedSum K K' K'' ∧ R K'' unknot) :
    ∃ G : CommGroup (Quot R), G.one = Quot.mk R unknot ∧
      ∀ K₁ K₂ K, IsConnectedSum K₁ K₂ K → G.mul (Quot.mk R K₁) (Quot.mk R K₂) = Quot.mk R K := by
  -- a connected sum of each pair of knots
  choose sum hs using exists_isConnectedSum
  have hrefl : ∀ K, R K K := fun K => hiso K K (Link.IsotopicB.refl K)
  -- the product of two classes
  let mul : Quot R → Quot R → Quot R :=
    Quot.lift₂ (fun K₁ K₂ => Quot.mk R (sum K₁ K₂))
      (fun K₁ K₂ K₂' h₂ => Quot.sound (hsum _ _ _ _ _ _ (hrefl K₁) h₂ (hs K₁ K₂) (hs K₁ K₂')))
      (fun K₁ K₁' K₂ h₁ => Quot.sound (hsum _ _ _ _ _ _ h₁ (hrefl K₂) (hs K₁ K₂) (hs K₁' K₂)))
  have hmul : ∀ K₁ K₂ K, IsConnectedSum K₁ K₂ K →
      mul (Quot.mk R K₁) (Quot.mk R K₂) = Quot.mk R K :=
    fun K₁ K₂ K h => Quot.sound (hiso _ _ ((hs K₁ K₂).isotopic h))
  have hcomm : ∀ x y, mul x y = mul y x := by
    rintro ⟨a⟩ ⟨b⟩
    exact (hmul _ _ _ (hs b a).comm).trans (hmul _ _ _ (hs b a)).symm
  have hassoc : ∀ x y z, mul (mul x y) z = mul x (mul y z) := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    obtain ⟨d, hd, hd'⟩ := (hs a b).assoc (hs (sum a b) c)
    exact ((congrArg (mul (Quot.mk R a)) (hmul _ _ _ hd)).trans (hmul _ _ _ hd')).symm
  have hone : ∀ x, mul x (Quot.mk R unknot) = x := by
    rintro ⟨a⟩
    exact hmul _ _ _ (isConnectedSum_unknot_right a)
  have hex : ∀ x, ∃ y, mul y x = Quot.mk R unknot := by
    rintro ⟨a⟩
    obtain ⟨a', a'', h, h'⟩ := hinv a
    exact ⟨Quot.mk R a', (hcomm _ _).trans ((hmul _ _ _ h).trans (Quot.sound h'))⟩
  choose inv hinv' using hex
  exact ⟨{ mul := mul
           mul_assoc := hassoc
           one := Quot.mk R unknot
           one_mul := fun x => (hcomm _ x).trans (hone x)
           mul_one := hone
           inv := inv
           inv_mul_cancel := hinv'
           mul_comm := hcomm }, rfl, hmul⟩

end Knot
