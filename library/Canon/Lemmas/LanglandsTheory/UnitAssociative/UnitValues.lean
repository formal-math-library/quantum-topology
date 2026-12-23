import Canon.Lemmas.LanglandsTheory.UnitAssociative.Bracketings
import Canon.Lemmas.LanglandsTheory.UnitAssociative.EdgeScalars
import Canon.Lemmas.LanglandsTheory.UnitAssociative.PairProduct
import Canon.Lemmas.LanglandsTheory.UnitAssociative.TensorLine
import Canon.Lemmas.LanglandsTheory.UnitAssociative.UnaryClasses
import Canon.Lemmas.LanglandsTheory.UnitAssociative.UnitLine

/-!
# The middle of two bracketings at unit points is a line

Two bracketings of three inputs, each with a square to a move with two inputs at a restriction and
a triangle to a common output, as at a point of three steps.  If these small moves are tensor
products on homology with the same values at the output along a comparison of their inputs, as at
the unit, the middle input has homology in degree zero alone, and there at most a line.

## Main results

* `LanglandsTheory.middle_line_of_squares`: the lemma in the family of modules;
* `LanglandsTheory.middle_line_of_isoSquares`: with the comparison of the small moves an edge.
-/

noncomputable section

universe u

open CategoryTheory Simplicial InfinityCat DerivedGeometry DerivedGeometry.Koszul CommDGAlgCat

namespace LanglandsTheory

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {a b c a' c' d b₁ a₁' c₁' : (moduleFamily k) _⦋0⦌}

/-- **The middle input of two bracketings with squares is a line in degree zero.**  The small move
of the second bracketing has at the output the values of that of the first along a comparison
`θ₁`, `θ₂` of inputs, and the first and the last input have homology. -/
theorem middle_line_of_squares {f : SSet.Edge a b} {g : SSet.Edge b c}
    {h : SSet.Edge a c} {eg : SSet.Edge b a'} {eg' : SSet.Edge c c'} {f' : SSet.Edge a' c'}
    {eh : SSet.Edge b c'} {R : SSet.Edge c d} {R' : SSet.Edge c' d}
    (T : SSet.Edge.CompStruct f g h) (U : SSet.Edge.CompStruct g eg' eh)
    (U' : SSet.Edge.CompStruct eg f' eh) (V : SSet.Edge.CompStruct eg' R' R)
    {f₁ : SSet.Edge a b₁} {g₁ : SSet.Edge b₁ c} {eg₁ : SSet.Edge b₁ a₁'}
    {eg₁' : SSet.Edge c c₁'} {f₁' : SSet.Edge a₁' c₁'} {eh₁ : SSet.Edge b₁ c₁'}
    {R₁' : SSet.Edge c₁' d}
    (T₁ : SSet.Edge.CompStruct f₁ g₁ h) (U₁ : SSet.Edge.CompStruct g₁ eg₁' eh₁)
    (U₁' : SSet.Edge.CompStruct eg₁ f₁' eh₁) (V₁ : SSet.Edge.CompStruct eg₁' R₁' R)
    {p₁ p₂ p₃ : Fin (vertexTuple a).index.card} (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃)
    {i₁₂ i₃ : Fin (vertexTuple b).index.card} {i₁ i₂₃ : Fin (vertexTuple b₁).index.card}
    {k₁₂ k₃ : Fin (vertexTuple a').index.card} (hk : k₁₂ ≠ k₃)
    {k₁ k₂₃ : Fin (vertexTuple a₁').index.card}
    {j : Fin (vertexTuple c).index.card} {m : Fin (vertexTuple c').index.card}
    {m₁ : Fin (vertexTuple c₁').index.card} {l : Fin (vertexTuple d).index.card}
    (hf : fibre (levelEdgeMap f).indexHom i₁₂ = {p₁, p₂})
    (hf₃ : fibre (levelEdgeMap f).indexHom i₃ = {p₃})
    (he₁₂ : fibre (levelEdgeMap eg).indexHom k₁₂ = {i₁₂})
    (he₃ : fibre (levelEdgeMap eg).indexHom k₃ = {i₃})
    (hf' : fibre (levelEdgeMap f').indexHom m = {k₁₂, k₃})
    (hj : fibre (levelEdgeMap eg').indexHom m = {j})
    (hR : fibre (levelEdgeMap R).indexHom l = {j})
    (hR' : fibre (levelEdgeMap R').indexHom l = {m})
    (hf₁ : fibre (levelEdgeMap f₁).indexHom i₁ = {p₁})
    (hf₂₃ : fibre (levelEdgeMap f₁).indexHom i₂₃ = {p₂, p₃})
    (he₁ : fibre (levelEdgeMap eg₁).indexHom k₁ = {i₁})
    (he₂₃ : fibre (levelEdgeMap eg₁).indexHom k₂₃ = {i₂₃})
    (hj₁ : fibre (levelEdgeMap eg₁').indexHom m₁ = {j})
    (hR₁' : fibre (levelEdgeMap R₁').indexHom l = {m₁})
    (cf : ∀ S v, crossing (levelEdgeMap f).indexHom S v = 0)
    (cg : ∀ S v, crossing (levelEdgeMap g).indexHom S v = 0)
    (ce : ∀ S v, crossing (levelEdgeMap eg).indexHom S v = 0)
    (cf₁ : ∀ S v, crossing (levelEdgeMap f₁).indexHom S v = 0)
    (cg₁ : ∀ S v, crossing (levelEdgeMap g₁).indexHom S v = 0)
    (ce₁ : ∀ S v, crossing (levelEdgeMap eg₁).indexHom S v = 0)
    (hq₁₂ : ∀ n, Function.Bijective (unaryClass (levelEdgeMap eg) k₁₂ he₁₂ n))
    (hq₃ : ∀ n, Function.Bijective (unaryClass (levelEdgeMap eg) k₃ he₃ n))
    (hqj : ∀ n, Function.Surjective (unaryClass (levelEdgeMap eg') m hj n))
    (hqR : ∀ n, Function.Injective (unaryClass (levelEdgeMap R) l hR n))
    (H₁₂ : IsHomologyTensor (levelEdgeMap f) i₁₂) (H₂₃ : IsHomologyTensor (levelEdgeMap f₁) i₂₃)
    (H : IsHomologyTensor (levelEdgeMap f') m)
    (hA : IsField (vertexTuple a).alg.zeroHomology) (hA' : IsField (vertexTuple a').alg.zeroHomology)
    (θ₁ : ∀ n, ((vertexTuple a₁').obj k₁).homology n →+ ((vertexTuple a').obj k₁₂).homology n)
    (θ₂ : ∀ n, ((vertexTuple a₁').obj k₂₃).homology n → ((vertexTuple a').obj k₃).homology n)
    (hθ : ∀ (e : Fin (vertexTuple a').index.card → ℤ)
      (ξ : ∀ i, ((vertexTuple a').obj i).homology (e i))
      (e' : Fin (vertexTuple a₁').index.card → ℤ)
      (ξ' : ∀ i, ((vertexTuple a₁').obj i).homology (e' i)),
      (⟨_, ξ k₁₂⟩ : Σ n, ((vertexTuple a').obj k₁₂).homology n) = ⟨_, θ₁ _ (ξ' k₁)⟩ →
      (⟨_, ξ k₃⟩ : Σ n, ((vertexTuple a').obj k₃).homology n) = ⟨_, θ₂ _ (ξ' k₂₃)⟩ →
      (⟨_, unaryClass (levelEdgeMap R') l hR' _ (classValue (levelEdgeMap f') m ξ)⟩ :
          Σ n, ((vertexTuple d).obj l).homology n) =
        ⟨_, unaryClass (levelEdgeMap R₁') l hR₁' _ (classValue (levelEdgeMap f₁') m₁ ξ')⟩)
    (hscale : ∀ (n : ℤ) (s : (vertexTuple a').alg.zeroHomology)
      (x : ((vertexTuple a).obj p₁).homology n), ∃ t : (vertexTuple a).alg.zeroHomology,
      θ₁ n (unaryClass (levelEdgeMap eg₁) k₁ he₁ n
          (unaryClass (levelEdgeMap f₁) i₁ hf₁ n (t • x))) =
        s • θ₁ n (unaryClass (levelEdgeMap eg₁) k₁ he₁ n
          (unaryClass (levelEdgeMap f₁) i₁ hf₁ n x)))
    {n₁ n₃ : ℤ} {x₁ : ((vertexTuple a).obj p₁).homology n₁} (hx₁ : x₁ ≠ 0)
    {x₃ : ((vertexTuple a).obj p₃).homology n₃}
    (hx₃ : unaryClass (levelEdgeMap f) i₃ hf₃ n₃ x₃ ≠ 0) :
    (∀ q (x : ((vertexTuple a).obj p₂).homology q), x ≠ 0 → q = 0) ∧
      ∀ x : ((vertexTuple a).obj p₂).homology 0, x ≠ 0 →
        ∀ y, ∃ t : (vertexTuple a).alg.zeroHomology, t • x = y := by
  classical
  let _ : Field (vertexTuple a).alg.zeroHomology := hA.toField
  let _ : Field (vertexTuple a').alg.zeroHomology := hA'.toField
  obtain ⟨M₁, hM₁, hdet₁⟩ := H₁₂.exists_pairProduct h₁₂ hf
  obtain ⟨M₂, hM₂, -⟩ := H₂₃.exists_pairProduct h₂₃ hf₂₃
  obtain ⟨M, hM, hdet⟩ := H.exists_pairProduct hk hf'
  let E := unaryClass (levelEdgeMap eg) k₁₂ he₁₂
  let E₃ := unaryClass (levelEdgeMap eg) k₃ he₃
  let α : ∀ n, ((vertexTuple a).obj p₁).homology n →+ ((vertexTuple a').obj k₁₂).homology n :=
    fun n => (θ₁ n).comp ((unaryClass (levelEdgeMap eg₁) k₁ he₁ n).comp
      (unaryClass (levelEdgeMap f₁) i₁ hf₁ n))
  let β : ∀ q r, ((vertexTuple a).obj p₂).homology q → ((vertexTuple a).obj p₃).homology r →
      ((vertexTuple a').obj k₃).homology (q + r) := fun q r y z =>
    θ₂ _ (unaryClass (levelEdgeMap eg₁) k₂₃ he₂₃ _ (M₂ q r y z))
  let γ : ∀ r, ((vertexTuple a).obj p₃).homology r → ((vertexTuple a').obj k₃).homology r :=
    fun r z => E₃ r (unaryClass (levelEdgeMap f) i₃ hf₃ r z)
  have hdet₁' : ∀ (φ : ∀ i, ((vertexTuple a).obj p₁).homology i →ₗ[(vertexTuple a).alg.zeroHomology]
      (vertexTuple a).alg.zeroHomology)
      (ψ : ∀ i, ((vertexTuple a).obj p₂).homology i →ₗ[(vertexTuple a).alg.zeroHomology]
        (vertexTuple a).alg.zeroHomology),
      ∃ Φ : ∀ n, ((vertexTuple a').obj k₁₂).homology n →+ (vertexTuple a).alg.zeroHomology,
        ∀ p q x y, Φ _ (E _ (M₁ p q x y)) = φ p x * ψ q y := fun φ ψ => by
    obtain ⟨Φ, hΦ⟩ := hdet₁ φ ψ
    refine ⟨fun n => (Φ n).comp (AddEquiv.ofBijective _ (hq₁₂ n)).symm.toAddMonoidHom,
      fun p q x y => Eq.trans ?_ (hΦ p q x y)⟩
    exact congrArg (Φ _) ((AddEquiv.ofBijective _ (hq₁₂ _)).symm_apply_apply _)
  have heq : ∀ p q r (x : ((vertexTuple a).obj p₁).homology p)
      (y : ((vertexTuple a).obj p₂).homology q) (z : ((vertexTuple a).obj p₃).homology r),
      (⟨_, M _ r (E _ (M₁ p q x y)) (γ r z)⟩ : Σ n, ((vertexTuple c').obj m).homology n) =
        ⟨_, M p _ (α p x) (β q r y z)⟩ := by
    intro p q r x y z
    let s : ∀ c, Σ n, ((vertexTuple a).obj c).homology n :=
      Function.update (Function.update (Function.update (fun _ => ⟨0, 0⟩) p₁ ⟨p, x⟩) p₂ ⟨q, y⟩)
        p₃ ⟨r, z⟩
    have s₁ : s p₁ = ⟨p, x⟩ := by simp [s, h₁₂, h₁₃]
    have s₂ : s p₂ = ⟨q, y⟩ := by simp [s, h₂₃]
    have s₃ : s p₃ = ⟨r, z⟩ := by simp [s]
    let ξ := fun c => (s c).2
    let η := fun i => classValue (levelEdgeMap f) i ξ
    let η₁ := fun i => classValue (levelEdgeMap f₁) i ξ
    let κ := fun i => classValue (levelEdgeMap eg) i η
    let κ₁ := fun i => classValue (levelEdgeMap eg₁) i η₁
    let t : ∀ i, Σ n, ((vertexTuple a').obj i).homology n :=
      Function.update (Function.update (fun _ => ⟨0, 0⟩) k₁₂ ⟨_, θ₁ _ (κ₁ k₁)⟩)
        k₃ ⟨_, θ₂ _ (κ₁ k₂₃)⟩
    have t₁ : t k₁₂ = ⟨_, θ₁ _ (κ₁ k₁)⟩ := by simp [t, hk]
    have t₃ : t k₃ = ⟨_, θ₂ _ (κ₁ k₂₃)⟩ := by simp [t]
    let C := Σ n, ((vertexTuple c').obj m).homology n
    let μ (u : Σ n, ((vertexTuple a').obj k₁₂).homology n)
        (v : Σ n, ((vertexTuple a').obj k₃).homology n) : C := ⟨_, M u.1 v.1 u.2 v.2⟩
    let push {D : ModuleTuple.{u} k} (G : D ⟶ vertexTuple d) {i : Fin D.index.card}
        (hi : fibre G.indexHom l = {i}) (u : Σ n, (D.obj i).homology n) :
        Σ n, ((vertexTuple d).obj l).homology n := ⟨u.1, unaryClass G l hi _ u.2⟩
    have small : push (levelEdgeMap R') hR' ⟨_, classValue (levelEdgeMap f') m κ⟩ =
        push (levelEdgeMap R) hR ⟨_, classValue (levelEdgeMap g) j η⟩ := by
      refine (congrArg (push (levelEdgeMap R') hR')
        ((sigma_classValue_bracketings U U' m (cg _ _) (ce _ _) η).symm.trans
          (sigma_classValue_unary _ hj _))).trans ?_
      exact congrArg (Sigma.mk _) (unaryClass_comp V hj hR' hR _ _)
    have small₁ : push (levelEdgeMap R₁') hR₁' ⟨_, classValue (levelEdgeMap f₁') m₁ κ₁⟩ =
        push (levelEdgeMap R) hR ⟨_, classValue (levelEdgeMap g₁) j η₁⟩ := by
      refine (congrArg (push (levelEdgeMap R₁') hR₁')
        ((sigma_classValue_bracketings U₁ U₁' m₁ (cg₁ _ _) (ce₁ _ _) η₁).symm.trans
          (sigma_classValue_unary _ hj₁ _))).trans ?_
      exact congrArg (Sigma.mk _) (unaryClass_comp V₁ hj₁ hR₁' hR _ _)
    have hinj : Function.Injective (push (levelEdgeMap R') hR') := by
      rintro ⟨n, u⟩ ⟨n', u'⟩ e
      obtain rfl : n = n' := congrArg Sigma.fst e
      exact congrArg (Sigma.mk n)
        (injective_unaryClass_of_comp V hj hR' hR n (hqj n) (hqR n) (sigma_mk_injective e))
    have key : (⟨_, classValue (levelEdgeMap f') m κ⟩ : C) =
        ⟨_, classValue (levelEdgeMap f') m fun i => (t i).2⟩ :=
      hinj (small.trans ((congrArg (push (levelEdgeMap R) hR)
        (sigma_classValue_bracketings T T₁ j (cf _ _) (cf₁ _ _) ξ)).trans
          (small₁.symm.trans (hθ _ (fun i => (t i).2) _ κ₁ t₁ t₃).symm)))
    refine Eq.trans ?_ ((hM _ κ).symm.trans (key.trans ((hM _ _).trans ?_)))
    · change μ ⟨_, E _ (M₁ p q x y)⟩ ⟨_, γ r z⟩ = μ ⟨_, κ k₁₂⟩ ⟨_, κ k₃⟩
      refine (congrArg₂ μ ((sigma_classValue_unary _ he₁₂ η).trans (congrArg
        (fun u : Σ n, ((vertexTuple b).obj i₁₂).homology n =>
          (⟨u.1, E _ u.2⟩ : Σ n, ((vertexTuple a').obj k₁₂).homology n))
        ((hM₁ _ ξ).trans (congrArg₂ (fun u v => (⟨_, M₁ u.1 v.1 u.2 v.2⟩ :
          Σ n, ((vertexTuple b).obj i₁₂).homology n)) s₁ s₂))))
        ((sigma_classValue_unary _ he₃ η).trans (congrArg
        (fun u : Σ n, ((vertexTuple b).obj i₃).homology n =>
          (⟨u.1, E₃ _ u.2⟩ : Σ n, ((vertexTuple a').obj k₃).homology n))
        ((sigma_classValue_unary _ hf₃ ξ).trans (congrArg (fun u =>
          (⟨_, unaryClass (levelEdgeMap f) i₃ hf₃ u.1 u.2⟩ :
            Σ n, ((vertexTuple b).obj i₃).homology n)) s₃))))).symm
    · change μ (t k₁₂) (t k₃) = μ ⟨p, α p x⟩ ⟨_, β q r y z⟩
      refine congrArg₂ μ (t₁.trans ?_) (t₃.trans ?_)
      · exact congrArg (fun u : Σ n, ((vertexTuple a₁').obj k₁).homology n =>
          (⟨u.1, θ₁ _ u.2⟩ : Σ n, ((vertexTuple a').obj k₁₂).homology n))
          ((sigma_classValue_unary _ he₁ η₁).trans (congrArg
            (fun u : Σ n, ((vertexTuple b₁).obj i₁).homology n =>
              (⟨u.1, unaryClass (levelEdgeMap eg₁) k₁ he₁ _ u.2⟩ :
                Σ n, ((vertexTuple a₁').obj k₁).homology n))
            ((sigma_classValue_unary _ hf₁ ξ).trans (congrArg (fun u =>
              (⟨_, unaryClass (levelEdgeMap f₁) i₁ hf₁ u.1 u.2⟩ :
                Σ n, ((vertexTuple b₁).obj i₁).homology n)) s₁))))
      · exact congrArg (fun u : Σ n, ((vertexTuple a₁').obj k₂₃).homology n =>
          (⟨u.1, θ₂ _ u.2⟩ : Σ n, ((vertexTuple a').obj k₃).homology n))
          ((sigma_classValue_unary _ he₂₃ η₁).trans (congrArg
            (fun u : Σ n, ((vertexTuple b₁).obj i₂₃).homology n =>
              (⟨u.1, unaryClass (levelEdgeMap eg₁) k₂₃ he₂₃ _ u.2⟩ :
                Σ n, ((vertexTuple a₁').obj k₂₃).homology n))
            ((hM₂ _ ξ).trans (congrArg₂ (fun u v => (⟨_, M₂ u.1 v.1 u.2 v.2⟩ :
              Σ n, ((vertexTuple b₁).obj i₂₃).homology n)) s₂ s₃))))
  have hx₃' : γ n₃ x₃ ≠ 0 := (map_ne_zero_iff _ (hq₃ n₃).1).2 hx₃
  exact ⟨fun q x hx => TensorLine.middle_degree_eq_zero hdet₁' hdet α γ β heq hx₁ hx₃' hx,
    fun x hx y => TensorLine.middle_exists_smul_eq hdet₁' hdet α γ β heq hx₁ hx₃'
      (fun s z => hscale n₁ s z) hx y⟩

variable {a₁ c₁ d₁ : (moduleFamily k) _⦋0⦌}

/-- **The same with an edge as comparison**: an edge from the small part of the second bracketing to
that of the first, with a square to the small moves and a triangle to the output. -/
theorem middle_line_of_isoSquares {f : SSet.Edge a b} {g : SSet.Edge b c}
    {h : SSet.Edge a c} {eg : SSet.Edge b a'} {eg' : SSet.Edge c c'} {f' : SSet.Edge a' c'}
    {eh : SSet.Edge b c'} {R : SSet.Edge c d} {R' : SSet.Edge c' d}
    (T : SSet.Edge.CompStruct f g h) (U : SSet.Edge.CompStruct g eg' eh)
    (U' : SSet.Edge.CompStruct eg f' eh) (V : SSet.Edge.CompStruct eg' R' R)
    {f₁ : SSet.Edge a₁ b₁} {g₁ : SSet.Edge b₁ c₁} {h₁ : SSet.Edge a₁ c₁} {eg₁ : SSet.Edge b₁ a₁'}
    {eg₁' : SSet.Edge c₁ c₁'} {f₁' : SSet.Edge a₁' c₁'} {eh₁ : SSet.Edge b₁ c₁'}
    {R₁ : SSet.Edge c₁ d₁} {R₁' : SSet.Edge c₁' d₁}
    (T₁ : SSet.Edge.CompStruct f₁ g₁ h₁) (U₁ : SSet.Edge.CompStruct g₁ eg₁' eh₁)
    (U₁' : SSet.Edge.CompStruct eg₁ f₁' eh₁) (V₁ : SSet.Edge.CompStruct eg₁' R₁' R₁)
    (ea : a₁ = a) (ec : c₁ = c) (ed : d₁ = d) (hh : h₁.edge = h.edge) (hR₀ : R₁.edge = R.edge)
    {u : SSet.Edge a₁' a'} {uc : SSet.Edge c₁' c'} {hu : SSet.Edge a₁' c'}
    {R₂ : SSet.Edge c₁' d}
    (W : SSet.Edge.CompStruct f₁' uc hu) (W' : SSet.Edge.CompStruct u f' hu)
    (Vu : SSet.Edge.CompStruct uc R' R₂) (hR₂₀ : R₂.edge = R₁'.edge)
    {p₁ p₂ p₃ : Fin (vertexTuple a).index.card} (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃)
    {q₁ q₂ q₃ : Fin (vertexTuple a₁).index.card} (hq₁ : (q₁ : ℕ) = p₁) (hq₂ : (q₂ : ℕ) = p₂)
    (hq₃' : (q₃ : ℕ) = p₃)
    {i₁₂ i₃ : Fin (vertexTuple b).index.card} {i₁ i₂₃ : Fin (vertexTuple b₁).index.card}
    {k₁₂ k₃ : Fin (vertexTuple a').index.card} (hk : k₁₂ ≠ k₃)
    {k₁ k₂₃ : Fin (vertexTuple a₁').index.card}
    {j : Fin (vertexTuple c).index.card} {m : Fin (vertexTuple c').index.card}
    {j₁ : Fin (vertexTuple c₁).index.card}
    {m₁ : Fin (vertexTuple c₁').index.card} {l : Fin (vertexTuple d).index.card}
    {l₁ : Fin (vertexTuple d₁).index.card} (hl : (l₁ : ℕ) = l)
    (hf : fibre (levelEdgeMap f).indexHom i₁₂ = {p₁, p₂})
    (hf₃ : fibre (levelEdgeMap f).indexHom i₃ = {p₃})
    (he₁₂ : fibre (levelEdgeMap eg).indexHom k₁₂ = {i₁₂})
    (he₃ : fibre (levelEdgeMap eg).indexHom k₃ = {i₃})
    (hf' : fibre (levelEdgeMap f').indexHom m = {k₁₂, k₃})
    (hj : fibre (levelEdgeMap eg').indexHom m = {j})
    (hR : fibre (levelEdgeMap R).indexHom l = {j})
    (hR' : fibre (levelEdgeMap R').indexHom l = {m})
    (hf₁ : fibre (levelEdgeMap f₁).indexHom i₁ = {q₁})
    (hf₂₃ : fibre (levelEdgeMap f₁).indexHom i₂₃ = {q₂, q₃})
    (he₁ : fibre (levelEdgeMap eg₁).indexHom k₁ = {i₁})
    (he₂₃ : fibre (levelEdgeMap eg₁).indexHom k₂₃ = {i₂₃})
    (hj₁ : fibre (levelEdgeMap eg₁').indexHom m₁ = {j₁})
    (hR₁ : fibre (levelEdgeMap R₁).indexHom l₁ = {j₁})
    (hR₁' : fibre (levelEdgeMap R₁').indexHom l₁ = {m₁})
    (hu₁ : fibre (levelEdgeMap u).indexHom k₁₂ = {k₁})
    (hu₃ : fibre (levelEdgeMap u).indexHom k₃ = {k₂₃})
    (huc : fibre (levelEdgeMap uc).indexHom m = {m₁})
    (cf : ∀ S v, crossing (levelEdgeMap f).indexHom S v = 0)
    (cg : ∀ S v, crossing (levelEdgeMap g).indexHom S v = 0)
    (ce : ∀ S v, crossing (levelEdgeMap eg).indexHom S v = 0)
    (cf₁ : ∀ S v, crossing (levelEdgeMap f₁).indexHom S v = 0)
    (cg₁ : ∀ S v, crossing (levelEdgeMap g₁).indexHom S v = 0)
    (ce₁ : ∀ S v, crossing (levelEdgeMap eg₁).indexHom S v = 0)
    (cf' : ∀ S v, crossing (levelEdgeMap f₁').indexHom S v = 0)
    (cu : ∀ S v, crossing (levelEdgeMap u).indexHom S v = 0)
    (hq₁₂ : ∀ n, Function.Bijective (unaryClass (levelEdgeMap eg) k₁₂ he₁₂ n))
    (hq₃ : ∀ n, Function.Bijective (unaryClass (levelEdgeMap eg) k₃ he₃ n))
    (hqj : ∀ n, Function.Surjective (unaryClass (levelEdgeMap eg') m hj n))
    (hqR : ∀ n, Function.Injective (unaryClass (levelEdgeMap R) l hR n))
    (sf₁ : IsIso (levelEdgeMap f₁).algHom) (se₁ : IsIso (levelEdgeMap eg₁).algHom)
    (su : IsIso (levelEdgeMap u).algHom)
    (H₁₂ : IsHomologyTensor (levelEdgeMap f) i₁₂) (H₂₃ : IsHomologyTensor (levelEdgeMap f₁) i₂₃)
    (H : IsHomologyTensor (levelEdgeMap f') m)
    (hA : IsField (vertexTuple a).alg.zeroHomology) (hA' : IsField (vertexTuple a').alg.zeroHomology)
    {n₁ n₃ : ℤ} {x₁ : ((vertexTuple a).obj p₁).homology n₁} (hx₁ : x₁ ≠ 0)
    {x₃ : ((vertexTuple a).obj p₃).homology n₃}
    (hx₃ : unaryClass (levelEdgeMap f) i₃ hf₃ n₃ x₃ ≠ 0) :
    (∀ q (x : ((vertexTuple a).obj p₂).homology q), x ≠ 0 → q = 0) ∧
      ∀ x : ((vertexTuple a).obj p₂).homology 0, x ≠ 0 →
        ∀ y, ∃ t : (vertexTuple a).alg.zeroHomology, t • x = y := by
  subst ea ec ed
  obtain rfl : h₁ = h := SSet.Edge.ext hh
  obtain rfl : R₁ = R := SSet.Edge.ext hR₀
  obtain rfl : R₂ = R₁' := SSet.Edge.ext hR₂₀
  obtain rfl : l₁ = l := Fin.ext hl
  obtain rfl : j₁ = j := Finset.singleton_injective (hR₁.symm.trans hR)
  obtain rfl : q₁ = p₁ := Fin.ext hq₁
  obtain rfl : q₂ = p₂ := Fin.ext hq₂
  obtain rfl : q₃ = p₃ := Fin.ext hq₃'
  obtain ⟨M, hM, -⟩ := H.exists_pairProduct hk hf'
  refine middle_line_of_squares T U U' V T₁ U₁ U₁' V₁ h₁₂ h₁₃ h₂₃ hk hf hf₃ he₁₂ he₃ hf' hj hR hR'
    hf₁ hf₂₃ he₁ he₂₃ hj₁ hR₁' cf cg ce cf₁ cg₁ ce₁ hq₁₂ hq₃ hqj hqR H₁₂ H₂₃ H hA hA'
    (unaryClass (levelEdgeMap u) k₁₂ hu₁) (fun n => unaryClass (levelEdgeMap u) k₃ hu₃ n)
    (fun e ξ e' ξ' h₁ h₃ => ?_) (fun n s x => ?_) hx₁ hx₃
  · let push {D : ModuleTuple.{u} k} (G : D ⟶ vertexTuple d₁) {i : Fin D.index.card}
        (hi : fibre G.indexHom l₁ = {i}) (v : Σ n, (D.obj i).homology n) :
        Σ n, ((vertexTuple d₁).obj l₁).homology n := ⟨v.1, unaryClass G l₁ hi _ v.2⟩
    refine (congrArg (push (levelEdgeMap R') hR') (((hM _ ξ).trans ((congrArg₂
      (fun v w => (⟨_, M v.1 w.1 v.2 w.2⟩ : Σ n, ((vertexTuple c').obj m).homology n))
      (h₁.trans (sigma_classValue_unary _ hu₁ ξ').symm)
      (h₃.trans (sigma_classValue_unary _ hu₃ ξ').symm)).trans
        (hM _ fun i => classValue (levelEdgeMap u) i ξ').symm)).trans
      ((sigma_classValue_bracketings W W' m (cf' _ _) (cu _ _) ξ').symm.trans
        (sigma_classValue_unary _ huc _)))).trans ?_
    exact congrArg (Sigma.mk _) (unaryClass_comp Vu huc hR' hR₁' _ _)
  · obtain ⟨t₂, ht₂⟩ := exists_unaryClass_smul_eq (levelEdgeMap u) hu₁ (n := n)
      (surjective_zeroHomologyMap _) s
      (unaryClass (levelEdgeMap eg₁) k₁ he₁ n (unaryClass (levelEdgeMap f₁) i₁ hf₁ n x))
    obtain ⟨t₁, ht₁⟩ := exists_unaryClass_smul_eq (levelEdgeMap eg₁) he₁ (n := n)
      (surjective_zeroHomologyMap _) t₂ (unaryClass (levelEdgeMap f₁) i₁ hf₁ n x)
    obtain ⟨t, ht⟩ := exists_unaryClass_smul_eq (levelEdgeMap f₁) hf₁ (n := n)
      (surjective_zeroHomologyMap _) t₁ x
    exact ⟨t, by rw [ht, ht₁, ht₂]⟩

end LanglandsTheory

end
