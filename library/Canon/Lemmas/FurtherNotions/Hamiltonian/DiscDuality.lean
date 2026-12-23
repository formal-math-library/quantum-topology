/-
The two values of a field theory on the disc.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentInversion
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.FieldTheoryLaws
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Composite
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Stages
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Tensor
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Product.Symmetry

/-!
# The two values of a field theory on the disc

In a field theory that respects duality the values on the disc with its circle incoming and with its
circle outgoing are the same Hamiltonian algebra.

## Main results

* `FurtherNotions.Hamiltonian.isContraction_of_isReducedComposite`: a composite is a contraction.
* `FurtherNotions.Hamiltonian.isContraction_through`: gluing two algebras through a cotangent bundle.
* `HamiltonianAlgebra.IsReducedFieldTheory.isIsomorphicAlong_disc_iff`: the two values agree.
-/

noncomputable section

open TensorProduct RightComodule
open HamiltonianAlgebra (isomorphic_iff)

namespace FurtherNotions.Hamiltonian

section Contraction

open GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {α β γ κ : Type}

/-- A composite through the reduced zero locus is a quotient of the elements of the product that
are invariant modulo the radical of the moment ideal, with the brackets of invariant elements. -/
theorem exists_quotient_of_isReducedComposite
    {X : HamiltonianAlgebra fun _ : α ⊕ κ ↦ G} {Y : HamiltonianAlgebra fun _ : κ ⊕ γ ↦ G}
    {Z : HamiltonianAlgebra fun _ : α ⊕ γ ↦ G}
    (hZ : HamiltonianAlgebra.IsReducedComposite X.split Y.split Z.split)
    {J : Ideal (prod X Y).carrier}
    (hJ : (pairIdeal (prod X Y) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl)).radical = J) :
    ∃ (M : Subalgebra ℂ (prod X Y).carrier) (π : M →ₐ[ℂ] Z.carrier),
      (∀ z, z ∈ M ↔ ∀ k g,
        pairAct (prod X Y) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl) k g z - z ∈ J) ∧
      Function.Surjective π ∧ (∀ z : M, π z = 0 ↔ (z : (prod X Y).carrier) ∈ J) ∧
      (∀ z w : M,
        z.1 ∈ pairInvariants (prod X Y) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl) →
        w.1 ∈ pairInvariants (prod X Y) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl) →
          ∃ r : M, (r : (prod X Y).carrier) = (prod X Y).poisson.bracket z w ∧
            π r = Z.poisson.bracket (π z) (π w)) ∧
      (∀ b g (z : M), ∃ r : M, (r : (prod X Y).carrier) =
        ((prod X Y).action (Sum.map Sum.inl Sum.inr b)).act g z ∧ π r = (Z.action b).act g (π z)) ∧
      ∀ b ξ, ∃ r : M, (r : (prod X Y).carrier) =
        ((prod X Y).action (Sum.map Sum.inl Sum.inr b)).comoment ξ ∧
          π r = (Z.action b).comoment ξ := by
  obtain ⟨π, hπ, hker, ⟨-, hbr⟩, hl, hr, hml, hmr⟩ := hZ
  have hI : (HamiltonianAlgebra.momentIdeal X.split Y.split).radical = J := by
    rw [← hJ]
    refine congrArg Ideal.radical (congrArg Ideal.span (Set.ext fun z ↦ ⟨?_, ?_⟩))
    · rintro ⟨⟨k, ξ⟩, rfl⟩
      exact ⟨(k, ξ), congrArg₂ (· + ·) (prod_comoment_inl _ ξ) (prod_comoment_inr _ ξ)⟩
    · rintro ⟨⟨k, ξ⟩, rfl⟩
      exact ⟨⟨k, ξ⟩, (congrArg₂ (· + ·) (prod_comoment_inl _ ξ) (prod_comoment_inr _ ξ)).symm⟩
  have hact : ∀ k g (z : (prod X Y).carrier), HamiltonianAlgebra.diagonalAct X.split Y.split k g z =
      pairAct (prod X Y) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl) k g z := by
    intro k g z
    show Algebra.TensorProduct.map ((X.action (.inr k)).act g) ((Y.action (.inl k)).act g) z =
      ((prod X Y).action (.inl (.inr k))).act g (((prod X Y).action (.inr (.inl k))).act g z)
    rw [prod_act_inl, prod_act_inr]
    exact DFunLike.congr_fun (Algebra.TensorProduct.ext' fun u v ↦ rfl :
      Algebra.TensorProduct.map ((X.action (.inr k)).act g) ((Y.action (.inl k)).act g) =
        (Algebra.TensorProduct.map ((X.action (.inr k)).act g) (AlgHom.id ℂ Y.carrier)).comp
          (Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier) ((Y.action (.inl k)).act g))) z
  have hinv : ∀ z ∈ pairInvariants (prod X Y) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl),
      z ∈ HamiltonianAlgebra.invariantsModulo X.split Y.split
        (HamiltonianAlgebra.momentIdeal X.split Y.split) := fun z hz k g ↦ by
    have h := (hact k g z).trans (mem_pairInvariants.1 hz k g)
    exact (sub_eq_zero.2 h).symm ▸ Ideal.zero_mem _
  refine ⟨HamiltonianAlgebra.invariantsModulo X.split Y.split
    (HamiltonianAlgebra.momentIdeal X.split Y.split).radical, π, fun z ↦ ?_, hπ,
      fun z ↦ (hker z).trans (iff_of_eq (congrArg (_ ∈ ·) hI)),
      fun z w hz hw ↦ hbr z w (hinv _ hz) (hinv _ hw), ?_, ?_⟩
  · exact forall_congr' fun k ↦ forall_congr' fun g ↦ by
      rw [← hI, ← hact]
      exact Iff.rfl
  · rintro (a | c) g z
    · obtain ⟨r, hr, hr'⟩ := hl a g z
      exact ⟨r, hr.trans (DFunLike.congr_fun (prod_act_inl (Sum.inl a) g) z.1).symm, hr'⟩
    · obtain ⟨r, hr, hr'⟩ := hr c g z
      exact ⟨r, hr.trans (DFunLike.congr_fun (prod_act_inr (Sum.inr c) g) z.1).symm, hr'⟩
  · rintro (a | c) ξ
    · obtain ⟨r, hr, hr'⟩ := hml a ξ
      exact ⟨r, hr.trans (prod_comoment_inl _ ξ).symm, hr'⟩
    · obtain ⟨r, hr, hr'⟩ := hmr c ξ
      exact ⟨r, hr.trans (prod_comoment_inr _ ξ).symm, hr'⟩

/-- The two factors of each pair that is glued in a composite are different. -/
theorem injective_middleLegs : Function.Injective
    (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl) : κ ⊕ κ → (α ⊕ κ) ⊕ (κ ⊕ γ)) := by
  rintro (a | a) (b | b) h <;> simp at h ⊢ <;> exact h

/-- A composite through the reduced zero locus is the contraction of the product along the middle
factors. -/
theorem isContraction_of_isReducedComposite [Finite κ] [Algebra.Smooth ℂ G.functions]
    {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
    {X : HamiltonianAlgebra fun _ : α ⊕ κ ↦ G} {Y : HamiltonianAlgebra fun _ : κ ⊕ γ ↦ G}
    {Z : HamiltonianAlgebra fun _ : α ⊕ γ ↦ G}
    (hZ : HamiltonianAlgebra.IsReducedComposite X.split Y.split Z.split) :
    IsContraction (prod X Y) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl)
      (Sum.map Sum.inl Sum.inr) Z := by
  let i : κ → (α ⊕ κ) ⊕ (κ ⊕ γ) := Sum.inl ∘ Sum.inr
  let j : κ → (α ⊕ κ) ⊕ (κ ⊕ γ) := Sum.inr ∘ Sum.inl
  have hij : Function.Injective (Sum.elim i j) := injective_middleLegs
  let J : Ideal (prod X Y).carrier := (pairIdeal (prod X Y) i j).radical
  obtain ⟨M, π, hM, hπ, hker, hbr, hact, hmom⟩ :=
    exists_quotient_of_isReducedComposite hZ (J := J) rfl
  let S := pairInvariants (prod X Y) i j
  have hle : S ≤ M := fun z hz ↦ (hM z).mpr fun k g ↦ by
    rw [mem_pairInvariants.mp hz k g, sub_self]
    exact Submodule.zero_mem _
  let φ : S →ₐ[ℂ] M := Subalgebra.inclusion hle
  have hleg : ∀ b : α ⊕ γ, ∀ k, Sum.map Sum.inl Sum.inr b ≠ i k ∧
      Sum.map Sum.inl Sum.inr b ≠ j k := fun b k ↦ by cases b <;> simp [i, j]
  have hlift : ∀ (x : (prod X Y).carrier) (hx : x ∈ S) (r : M), (r : (prod X Y).carrier) = x →
      φ ⟨x, hx⟩ = r := fun x hx r h ↦ Subtype.ext h.symm
  refine ⟨π.comp φ, ⟨fun u ↦ ?_, fun z ↦ hker (φ z)⟩, fun x y ↦ ?_, fun b g x ↦ ?_, fun b ξ ↦ ?_⟩
  · obtain ⟨z, rfl⟩ : ∃ z : M, π z = u := hπ u
    obtain ⟨R, hR₁, -, -, hR₄⟩ := exists_pairAveraging (X := prod X Y) hμ hij
    have h : π (φ ⟨R z.1, hR₁ _⟩ - z) = 0 := (hker _).mpr
      (hR₄ (J.restrictScalars ℂ) (fun k g y hy ↦ pairAct_mem_radical hij k g hy) z
        ((hM z.1).mp z.2))
    exact ⟨⟨R z.1, hR₁ _⟩, sub_eq_zero.mp ((map_sub π _ _).symm.trans h)⟩
  · obtain ⟨r, hr, hr'⟩ := hbr (φ x) (φ y) x.2 y.2
    exact ⟨⟨_, bracket_mem_pairInvariants x.2 y.2⟩, rfl, (congrArg π (hlift _ _ r hr)).trans hr'⟩
  · obtain ⟨r, hr, hr'⟩ := hact b g (φ x)
    exact ⟨⟨_, act_mem_pairInvariants (hleg b) g x.2⟩, rfl,
      (congrArg π (hlift _ _ r hr)).trans hr'⟩
  · obtain ⟨r, hr, hr'⟩ := hmom b ξ
    exact ⟨⟨_, comoment_mem_pairInvariants (hleg b) ξ⟩, rfl,
      (congrArg π (hlift _ _ r hr)).trans hr'⟩

/-- Exchanging the two factors of a cotangent bundle gives a cotangent bundle. -/
theorem isCotangent_reindex_sumComm [Algebra.Smooth ℂ G.functions]
    {T : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G} (hT : T.split.IsCotangent) :
    (T.reindex (Equiv.sumComm Unit Unit)).split.IsCotangent := by
  obtain ⟨ι, -, hb, hl, hr, hml, hmr⟩ := hT.exists_swap
  refine isCotangent_split_of_isomorphic (isomorphic_iff.2 ⟨ι, hb, ?_, ?_⟩) hT
  · rintro (_ | _) g x
    exacts [hl g x, hr g x]
  · rintro (_ | _) ξ
    exacts [hml ξ, hmr ξ]

/-- The first and the last factor of a threefold product may be exchanged. -/
theorem prod_exchange (X : HamiltonianAlgebra fun _ : α ↦ G)
    (Y : HamiltonianAlgebra fun _ : β ↦ G) (W : HamiltonianAlgebra fun _ : γ ↦ G) :
    (prod (prod X Y) W).Isomorphic ((prod (prod W Y) X).reindex
      ((Equiv.sumAssoc α β γ).trans ((Equiv.sumComm α (β ⊕ γ)).trans
        ((Equiv.sumComm β γ).sumCongr (Equiv.refl α))))) :=
  isomorphic_trans (prod_assoc X Y W) (isomorphic_trans (isomorphic_reindex (isomorphic_trans
    (prod_comm X (prod Y W)) (isomorphic_reindex (isomorphic_trans
      (prod_congr (prod_comm Y W) (reindex_refl X)) (prod_reindex _ _ _ _)) _)) _)
    (isomorphic_trans (isomorphic_reindex (reindex_reindex _ _ _) _) (reindex_reindex _ _ _)))

open scoped Classical in
/-- The factors of `(D × E) × V` that are those of `D × E` when the first factor of `V` is glued
to the factor `b` of `E`. -/
def absorbedLegs (b : β) : α ⊕ β → (α ⊕ β) ⊕ (Unit ⊕ Unit) :=
  Sum.elim (fun x ↦ .inl (.inl x)) fun y ↦ if y = b then .inr (.inr ()) else .inl (.inr y)

/-- These factors and the two that are glued are different. -/
theorem injective_absorbedLegs (b : β) : Function.Injective (Sum.elim (absorbedLegs (α := α) b)
    (Sum.elim (fun _ : Unit ↦ .inl (.inr b)) fun _ : Unit ↦ .inr (.inl ()))) := by
  rintro ((x | y) | (_ | _)) ((x' | y') | (_ | _)) h <;> simp [absorbedLegs] at h ⊢ <;>
    (try split_ifs at h) <;> simp_all

/-- A cotangent bundle glued to a factor of a product renames this factor. -/
theorem isContraction_absorb [Algebra.Smooth ℂ G.functions]
    {V : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G} (hV : V.split.IsCotangent)
    (D : HamiltonianAlgebra fun _ : α ↦ G) [IsReduced D.carrier] [Algebra.FiniteType ℂ D.carrier]
    (E : HamiltonianAlgebra fun _ : β ↦ G) [IsReduced E.carrier] (b : β) :
    IsContraction (prod (prod D E) V) (fun _ : Unit ↦ .inl (.inr b)) (fun _ ↦ .inr (.inl ()))
      (absorbedLegs b) (prod D E) := by
  have h := (((isContraction_cotangent hV E b).swap fun _ ↦ Sum.inl_ne_inr).prod_left D).reindex
    (Equiv.sumComm α β)
  refine IsContraction.of_isomorphic_source ?_ (prod_exchange D E V)
  rw [isContraction_reindex_iff]
  convert h.of_isomorphic (isomorphic_symm (prod_comm D E)) using 1
  · rfl
  · rfl
  · funext c
    rcases c with x | y
    · rfl
    · by_cases hy : y = b <;> simp [absorbedLegs, hy]

/-- Gluing two algebras through a cotangent bundle is gluing them. -/
theorem isContraction_through [Algebra.Smooth ℂ G.functions] {μ : G.functions →ₗ[ℂ] ℂ}
    (hμ : IsNormalizedIntegral μ) {V : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G}
    (hV : V.split.IsCotangent) (D : HamiltonianAlgebra fun _ : α ↦ G) [IsReduced D.carrier]
    [Algebra.FiniteType ℂ D.carrier] (E : HamiltonianAlgebra fun _ : β ↦ G) [IsReduced E.carrier]
    {a : α} {b : β} {e : γ → α ⊕ β} (he : Function.Injective
      (Sum.elim e (Sum.elim (fun _ : Unit ↦ .inl a) fun _ : Unit ↦ .inr b)))
    {T : HamiltonianAlgebra fun _ : γ ↦ G}
    (hT : IsContraction (prod D E) (fun _ : Unit ↦ .inl a) (fun _ ↦ .inr b) e T) :
    IsContraction (prod (prod D E) V)
      (Sum.elim (fun _ : Unit ↦ .inl (.inr b)) fun _ : Unit ↦ .inl (.inl a))
      (Sum.elim (fun _ : Unit ↦ .inr (.inl ())) fun _ : Unit ↦ .inr (.inr ()))
      (Sum.inl ∘ e) T := by
  convert (isContraction_absorb hV D E b).stages hμ (injective_absorbedLegs b) he hT using 1
  · exact funext fun k ↦ by rcases k with _ | _ <;> rfl
  · exact funext fun k ↦ by rcases k with _ | _ <;> simp [absorbedLegs]
  · funext c
    have hc : e c ≠ .inr b := (leg_ne he c ()).2
    show Sum.inl (e c) = absorbedLegs b (e c)
    rcases hec : e c with x | y
    · rfl
    · simp [absorbedLegs, show y ≠ b from fun h ↦ hc (hec.trans (congrArg _ h))]

/-- A product is the tensor product with its factors relabelled. -/
theorem prod_isomorphic_of_isProduct {p : α → γ} {q : β → γ}
    {X : HamiltonianAlgebra fun _ : α ↦ G} {Y : HamiltonianAlgebra fun _ : β ↦ G}
    {P : HamiltonianAlgebra fun _ : γ ↦ G}
    (h : HamiltonianAlgebra.IsProduct (K := fun _ ↦ G) (p := p) (q := q) X Y P)
    (hpq : Function.Bijective (Sum.elim p q)) :
    (prod X Y).Isomorphic (P.reindex (Equiv.ofBijective _ hpq)) := by
  obtain ⟨-, e, he, hl, hr, hml, hmr⟩ := isProduct_iff.1 h
  refine isomorphic_iff.2 ⟨e, he, ?_, ?_⟩
  · rintro (a | b) g x
    · rw [prod_act_inl]
      exact DFunLike.congr_fun (Algebra.TensorProduct.ext' (hl a g) :
        e.toAlgHom.comp (Algebra.TensorProduct.map ((X.action a).act g) (AlgHom.id ℂ Y.carrier)) =
          ((P.action (p a)).act g).comp e.toAlgHom) x
    · rw [prod_act_inr]
      exact DFunLike.congr_fun (Algebra.TensorProduct.ext' (hr b g) :
        e.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier) ((Y.action b).act g)) =
          ((P.action (q b)).act g).comp e.toAlgHom) x
  · rintro (a | b) ξ
    · rw [prod_comoment_inl]
      exact hml a ξ
    · rw [prod_comoment_inr]
      exact hmr b ξ

end Contraction

open CategoryTheory BordismB BordismB.ClosedOrientedManifold HamiltonianAlgebra
open GarsideBaxter (MooreTachikawa.prod)
open GarsideBaxter.MooreTachikawa hiding prod

variable {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
  {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
    HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G}

/-- The two factors of a cotangent bundle may be named in either order. -/
theorem isCotangentAlong_of_equiv {α : Type} {X : HamiltonianAlgebra fun _ : α ↦ G}
    {v : Unit ⊕ Unit ≃ α} (h : X.IsCotangentAlong v) (w : Unit ⊕ Unit ≃ α) :
    X.IsCotangentAlong w := by
  have hσ : ∀ σ : Equiv.Perm (Unit ⊕ Unit), σ = Equiv.refl _ ∨ σ = Equiv.sumComm _ _ := by decide
  obtain hw | hw := hσ (w.trans v.symm)
  · obtain rfl : w = v := Equiv.ext fun x ↦ v.symm.injective (by
      simpa using DFunLike.congr_fun hw x)
    exact h
  · obtain rfl : w = (Equiv.sumComm _ _).trans v := Equiv.ext fun x ↦ v.symm.injective (by
      simpa using DFunLike.congr_fun hw x)
    exact isCotangent_reindex_sumComm h

/-- In a theory that respects duality the value on the disc with outgoing circle is that on the disc
with incoming circle. -/
theorem isCapValue_of_isIsomorphicAlong_disc {μ : G.functions →ₗ[ℂ] ℂ}
    (hμ : IsNormalizedIntegral μ) (hZ : IsReducedFieldTheory Z True)
    {D : HamiltonianAlgebra fun _ : Unit ↦ G}
    (hD : D.IsIsomorphicAlong (Z (Hom.mk disc)) discBoundary) : IsCapValue Z D := by
  let two : Unit ⊕ Unit ≃ ConnectedComponents (circle.sum circle).carrier :=
    (Equiv.sumComm Unit Unit).trans ((circleComponent.sumCongr circleComponent).trans
      (ConnectedComponents.equivSum circle.carrier circle.carrier).symm)
  have := isEmpty_components_empty 1
  let w := two.trans (Equiv.sumEmpty (ConnectedComponents (circle.sum circle).carrier)
    (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier)).symm
  have : Finite (ConnectedComponents (circle.sum circle).carrier) := .of_equiv _ two
  obtain ⟨X, T, e, hX, hT, hU⟩ := hZ.cap_of_disc hD
    (U := (Z (Hom.mk BordismB.cap)).reindex capEnd) (isomorphic_refl _)
  let C := ((Z (𝟙 circle)).reindex cylinderEnds).reindex (Equiv.sumComm Unit Unit)
  let V := (Z (Hom.mk pants ≫ Hom.mk BordismB.cap)).reindex w
  have hC : C.split.IsCotangent := isCotangent_reindex_sumComm (isCotangentValue_iff.1 hZ.1.1)
  have hV : V.split.IsCotangent := isCotangentAlong_of_equiv hZ.isCotangentAlong_tube w
  have : IsReduced C.carrier := hZ.isReduced (𝟙 circle)
  have : Algebra.FiniteType ℂ C.carrier := by
    obtain ⟨ε, -⟩ := isCotangent_iff.1 hC
    have := ComplexAlgebraicGroup.finiteType_cotangentFunctions G
    exact Algebra.FiniteType.equiv this ε
  have : IsReduced D.carrier := by
    obtain ⟨ε, -⟩ := isomorphic_iff.1 hD
    have : IsReduced ((Z (Hom.mk disc)).reindex discBoundary).carrier := hZ.isReduced (Hom.mk disc)
    exact isReduced_of_injective ε ε.injective
  have hD' : IsContraction (MooreTachikawa.prod C D) (fun _ : Unit ↦ .inl (.inl ()))
      (fun _ ↦ .inr ()) (fun _ ↦ .inl (.inr ())) D := by
    convert isContraction_cotangent hC D () using 1
    exact funext fun b ↦ (if_pos rfl).symm
  have h := isContraction_through hμ hV C D (by decide) hD'
  have hp := (isProduct_iff.1 hX).1
  let P := Equiv.ofBijective _ hp
  let A : (Unit ⊕ Unit) ⊕ Unit ≃ _ :=
    (((Equiv.sumComm Unit Unit).trans cylinderEnds).sumCongr discBoundary).trans P
  have hCD : (MooreTachikawa.prod C D).Isomorphic (X.reindex A) := by
    refine isomorphic_trans (prod_congr (reindex_reindex _ _ _) ?_) (isomorphic_trans
      (prod_reindex (Z (𝟙 circle)) (D.reindex discBoundary.symm) _ discBoundary)
      (isomorphic_trans (isomorphic_reindex (prod_isomorphic_of_isProduct hX hp) _)
        (reindex_reindex _ _ _)))
    exact isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hΦ := isomorphic_trans (prod_congr hCD (isomorphic_refl V)) (prod_reindex X
    (Z (Hom.mk pants ≫ Hom.mk BordismB.cap)) A w)
  have hc := ((isContraction_of_isReducedComposite hμ hT).comp_equiv two).reindex e
  refine isomorphic_trans (h.isomorphic (Z' := T.reindex e) ?_) (isomorphic_symm hU)
  refine IsContraction.of_isomorphic_source ((isContraction_reindex_iff (A.sumCongr w)).2 ?_) hΦ
  convert hc using 1
  · exact funext fun k ↦ by rcases k with _ | _ <;> rfl
  · exact funext fun k ↦ by rcases k with _ | _ <;> rfl
  · exact funext fun k ↦ (congrArg (Sum.map Sum.inl Sum.inr) (e.symm.injective rfl : e k =
      .inl (componentsInl circle (ClosedOrientedManifold.empty 1) (circleComponent ())))).symm

/-- In a theory that respects duality the two values on the disc are the same. -/
theorem _root_.HamiltonianAlgebra.IsReducedFieldTheory.isIsomorphicAlong_disc_iff
    {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ) (hZ : IsReducedFieldTheory Z True)
    {D : HamiltonianAlgebra fun _ : Unit ↦ G} :
    D.IsIsomorphicAlong (Z (Hom.mk disc)) discBoundary ↔ IsCapValue Z D :=
  ⟨isCapValue_of_isIsomorphicAlong_disc hμ hZ, fun hD ↦ isomorphic_trans hD
    (isomorphic_symm (isCapValue_of_isIsomorphicAlong_disc hμ hZ (isomorphic_refl _)))⟩

end FurtherNotions.Hamiltonian

end
