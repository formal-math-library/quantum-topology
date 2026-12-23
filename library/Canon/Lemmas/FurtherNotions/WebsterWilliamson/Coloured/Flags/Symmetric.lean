import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Central
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Splitting
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Schur.Operators
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.SymmetricClasses

/-!
# Symmetric polynomials in the classes of the indices of a strand

The Chern classes of the indices of a strand live on its flags. The exchanges of two indices keep
the classes that come from the strand, and a torus shows that the difference of two Chern classes
acts injectively. So the complete symmetric functions and the Schur functions of the Chern classes
come from the strand.

## Main definitions

* `WebsterWilliamson.Web.strand`: the web that consists of one strand.
* `WebsterWilliamson.Web.indexCharacter`: the character of an index.

## Main results

* `WebsterWilliamson.Web.exists_pull_eq_jtDet`: the Schur functions of the Chern classes of the
  indices preserve the classes of a strand.
* `WebsterWilliamson.Web.eq_zero_of_mul_eq`: the Chern classes of two indices have different
  products with each class of a Tate twist that is not zero.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts

variable {N : ℕ} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ)

/-- Maps that are related by elements of the group have the same inverse images of classes. -/
theorem QuotientStack.Map.Translation.exists_pull_eq {S T : QuotientStack k} {φ φ' : Map S T}
    (h : φ.Translation φ') (hφ : φ.IsSmooth) (hφ' : φ'.IsSmooth)
    (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) :
    ∃ α : (inverseImage hφ' ℤ_[ℓ]).obj X ≅ (inverseImage hφ ℤ_[ℓ]).obj X, ∀ x : Classes X,
      Classes.pull @hφ' X x = Classes.comap α.hom (Classes.pull @hφ X x) := by
  refine ⟨(h.inverseImageIso F @hφ @hφ' ℤ_[ℓ]).app X, fun x ↦ funext fun b ↦ funext fun n ↦ ?_⟩
  rw [Classes.comap_apply, Classes.pull_apply, Classes.pull_apply, extMap_refl, extMap_refl]
  exact h.mapExactFunctor_comp_constantIso F @hφ @hφ' ℓ b (x b n)

namespace Web.Hom.SplitsOff

variable {W W' : Web N} {f : W'.Hom W} {x : W.Edge} {D : Set (Fin N)} (h : f.SplitsOff x D)

/-- The powers of the class of an index that is split off are combinations of the small powers. -/
theorem exists_mul_pow_eq_sum [IsAlgClosed F] (hf : (f.map k).IsSmooth) {i : Fin N} (hi : i ∈ D)
    {r : ℕ} (hr : Fintype.card {q // W.edge x q = W.edge x i} = r)
    (Y : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])) (m : ℕ) (y : Classes Y) :
    ∃ a : Fin r → Classes Y, (c.mul (h.character k hi) ^ m) (Classes.pull @hf Y y) =
      ∑ l : Fin r, (c.mul (h.character k hi) ^ (l : ℕ)) (Classes.pull @hf Y (a l)) := by
  have h₀ := W.isSplit_fromSplitOff x i
  have hf₀ : ((W.fromSplitOff x i).map k).IsSmooth := h₀.isSmooth
  have hg : ((h.toSplitOff hi).map k).IsSmooth :=
    (h.toSplitOff hi).isSmooth_map k h.bijective_vertex.1 h.vertex_eq
  obtain ⟨a, ha⟩ := (h₀.bijective_sum_pow c @hf₀ hr Y).2 ((c.mul h₀.character ^ m)
    (Classes.pull @hf₀ Y y))
  refine ⟨a, ?_⟩
  obtain ⟨α, hα⟩ := Classes.exists_pull_pull @hg @hf₀ @hf rfl Y
  have key (l : ℕ) (y : Classes Y) : Classes.comap α.hom ((c.mul (h.character k hi) ^ l)
      (Classes.pull @hf Y y)) = Classes.pull @hg _ ((c.mul h₀.character ^ l)
        (Classes.pull @hf₀ Y y)) := by
    rw [c.pull_mul_pow @hg (χ := h.character k hi) fun _ _ _ _ ↦ rfl, hα, c.comap_mul_pow]
  refine (Classes.bijective_comap α.hom).1 ?_
  rw [key, ← ha, map_sum, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ (key l _).symm

end Web.Hom.SplitsOff

namespace Web

variable (n : ℕ)

/-- The web that consists of one strand. -/
def strand : Web n :=
  .ofEdge fun i ↦ ⟨0, i.pos⟩

theorem splitsOff_fromFlags_strand :
    (strand n).fromFlags.SplitsOff PUnit.unit (Set.range (id : Fin n → Fin n)) where
  bijective_vertex := Function.bijective_id
  bijective_edge := Function.bijective_id
  vertex_eq _ _ _ := id
  edge_eq hy := (hy rfl).elim
  edge_eq_iff i j := by simp [flags, fromFlags]

variable {n}

/-- The character of an index of a strand. -/
def indexCharacter (k : Type) [CommRing k] (i : Fin n) : Character ((strand n).flags.stack k) :=
  (splitsOff_fromFlags_strand n).character k (Set.mem_range_self i)

variable (P : Sheaf (etaleTopology ((strand n).stack k) F) (ModuleCat.{0} ℤ_[ℓ]))
  (hf : ((strand n).fromFlags.map k).IsSmooth)

/-- The exchange of two indices acts on the classes. -/
theorem exists_exchange (i j : Fin n) :
    ∃ τ : Module.End ℤ_[ℓ] (Classes ((inverseImage hf ℤ_[ℓ]).obj P)),
      (∀ y, τ (Classes.pull @hf P y) = Classes.pull @hf P y) ∧
      ∀ m x, τ ((c.mul (indexCharacter k i) ^ m) x) = (c.mul (indexCharacter k j) ^ m) (τ x) := by
  have : IsEmpty (strand n).Vertex := inferInstanceAs (IsEmpty Empty)
  have hσ : (swapMap (W := strand n) k i fun _ ↦ j).IsSmooth := isSmooth_swapMap k i fun _ ↦ j
  have hψ : (((strand n).fromFlags.map k).comp (swapMap k i fun _ ↦ j)).IsSmooth :=
    Map.IsSmooth.comp @hf @hσ
  obtain ⟨α, hα⟩ := Classes.exists_pull_pull @hσ @hf @hψ rfl P
  obtain ⟨β, hβ⟩ := (swapTranslation (W := strand n) (k := k) i (fun _ ↦ j)
    fun _ ↦ rfl).exists_pull_eq @hf @hψ P
  refine ⟨Classes.comap (β.inv ≫ α.inv) ∘ₗ Classes.pull @hσ _, fun y ↦ ?_, fun m x ↦ ?_⟩
  · rw [LinearMap.comp_apply, hα, hβ, Classes.comap_comap, Classes.comap_comap]
    simp [Classes.comap_id]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, c.pull_mul_pow @hσ (χ := indexCharacter k j)
      fun A _ _ g ↦ Units.ext ((blockSubgroup.conj_swap_apply i j _ i i).trans (by
        rw [Equiv.swap_apply_left]
        rfl)), c.comap_mul_pow]

variable {P} [IsAlgClosed F]

/-- The complete symmetric functions of the classes of the indices preserve the classes of a strand,
if the differences of the classes of the indices act injectively. -/
theorem exists_pull_eq_completeHom (hP : ∀ i j : Fin n, i ≠ j →
      ∀ x : Classes ((inverseImage hf ℤ_[ℓ]).obj P),
        c.mul (indexCharacter k i) x = c.mul (indexCharacter k j) x → x = 0) (m : ℕ)
    (y : Classes P) : ∃ y', Classes.pull @hf P y' =
      c.eval (indexCharacter k) (JacobiTrudi.completeHom MvPolynomial.X m)
        (Classes.pull @hf P y) := by
  refine Schur.exists_map_eq_completeHom_apply (q := Classes.pull @hf P)
    (c.eval (P := (inverseImage hf ℤ_[ℓ]).obj P) (indexCharacter k)) (fun i j hij x ↦ ?_)
    (fun y ↦ ?_) m y
  · rw [c.eval_X, c.eval_X]
    exact hP i j hij x
  · simp only [c.eval_X]
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · exact ⟨0, fun j ↦ j.elim0⟩
    let i : Fin n := ⟨0, hn⟩
    obtain ⟨a, ha⟩ : ∃ a : Fin n → Classes P, (c.mul (indexCharacter k i) ^ n)
        (Classes.pull @hf P y) = ∑ l : Fin n, (c.mul (indexCharacter k i) ^ (l : ℕ))
          (Classes.pull @hf P (a l)) :=
      (splitsOff_fromFlags_strand n).exists_mul_pow_eq_sum c @hf (Set.mem_range_self i)
        ((Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ rfl)).trans (Fintype.card_fin n)) P n y
    refine ⟨a, fun j ↦ ?_⟩
    obtain ⟨τ, hτ, hτ'⟩ := exists_exchange c P @hf i j
    simpa only [map_sum, hτ', hτ] using congrArg τ ha

/-- The Schur functions of the classes of the indices preserve the classes of a strand, if the
differences of the classes of the indices act injectively. -/
theorem exists_pull_eq_jtDet (hP : ∀ i j : Fin n, i ≠ j →
      ∀ x : Classes ((inverseImage hf ℤ_[ℓ]).obj P),
        c.mul (indexCharacter k i) x = c.mul (indexCharacter k j) x → x = 0) {l : ℕ}
    (b : Fin l → ℕ) (y : Classes P) : ∃ y', Classes.pull @hf P y' =
      c.eval (indexCharacter k) (JacobiTrudi.jtDet (JacobiTrudi.completeHom MvPolynomial.X) b)
        (Classes.pull @hf P y) :=
  Schur.exists_map_eq_jtDet_apply (q := Classes.pull @hf P)
    (φ := c.eval (P := (inverseImage hf ℤ_[ℓ]).obj P) (indexCharacter k))
    (exists_pull_eq_completeHom c @hf hP) b y

end Web

section Torus

variable {n : ℕ}

/-- The diagonal matrices with one entry that is not trivial. -/
def blockSubgroup.diagonalEntry (A : Type*) [CommRing A] (i : Fin n) :
    Aˣ →* blockSubgroup (id : Fin n → Fin n) A :=
  (blockSubgroup.diagonal id).comp (MonoidHom.mulSingle (fun _ ↦ Aˣ) i)

theorem blockSubgroup.map_diagonalEntry {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (i : Fin n) (u : Aˣ) : diagonalEntry B i (Units.map f.toMonoidHom u) =
      map id f (diagonalEntry A i u) :=
  (congrArg (diagonal id) (funext fun q ↦ (Pi.apply_mulSingle
    (fun _ ↦ Units.map f.toMonoidHom) (fun _ ↦ map_one _) i u q).symm)).trans
      (map_diagonal id f (Pi.mulSingle i u)).symm

theorem blockSubgroup.commute_id {A : Type*} [CommRing A]
    (g h : blockSubgroup (id : Fin n → Fin n) A) : Commute g h := by
  obtain ⟨t, rfl⟩ := bijective_diagonal.2 g
  obtain ⟨u, rfl⟩ := bijective_diagonal.2 h
  rw [Commute, SemiconjBy, ← map_mul, mul_comm, map_mul]

/-- The diagonal matrices with one entry that is not trivial are a central torus. -/
def Web.centralTorus (k : Type) [CommRing k] (i : Fin n) :
    CentralTorus ((strand n).flags.stack k) where
  hom A _ _ := ((strand n).flags.group A).symm.toMonoidHom.comp
    (MonoidHom.pi fun _ ↦ blockSubgroup.diagonalEntry A i)
  hom_map {_ B} _ _ _ _ f _ := ((strand n).flags.group B).injective <| funext fun _ ↦
    blockSubgroup.map_diagonalEntry f.toRingHom i _
  commute {A} _ _ g _ := ((strand n).flags.group A).injective <| funext fun y ↦
    blockSubgroup.commute_id ((strand n).flags.group A g y) _
  hom_smul {A} _ _ _ _ := ((strand n).flags.points A).injective (funext fun a : Empty ↦ a.elim)

omit [Fintype k] in
theorem Web.centralTorus_value {i j : Fin n} (h : i ≠ j) (A : Type) [CommRing A] [Algebra k A]
    (u : Aˣ) :
    (indexCharacter k i / indexCharacter k j).value A ((centralTorus k i).hom A u) = u := by
  have h' (l : Fin n) : (indexCharacter k l).value A ((centralTorus k i).hom A u) =
      (Pi.mulSingle i u : Fin n → Aˣ) l :=
    Units.ext (Matrix.diagonal_apply_eq (fun l ↦ ((Pi.mulSingle i u : Fin n → Aˣ) l : A)) l)
  refine (congrArg₂ (· / ·) (h' i) (h' j)).trans ?_
  rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h.symm, div_one]

theorem QuotientStack.ChernClasses.mul_mul_apply [IsAlgClosed F] {S : QuotientStack k}
    (χ χ' : Character S) {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} (x : Classes P) :
    c.mul (χ * χ') x = c.mul χ x + c.mul χ' x := by
  refine (c.eq_mul (fun b m hm ↦ ?_) fun {b b'} hb m ↦ ?_).symm
  · rw [Pi.add_apply, Pi.add_apply, c.mul_apply_of_lt χ hm, c.mul_apply_of_lt χ' hm, add_zero]
  · rw [Pi.add_apply, Pi.add_apply, c.mul_apply χ hb rfl, c.mul_apply χ' hb rfl, c.chern_mul,
      Ext.comp_add]

/-- The classes of two indices have different products with the classes of a Tate twist. -/
theorem Web.eq_zero_of_mul_eq [IsAlgClosed F] {i j : Fin n} (hij : i ≠ j)
    {P : Sheaf (etaleTopology ((strand n).flags.stack k) F) (ModuleCat.{0} ℤ_[ℓ])} {b : ℤ}
    (e : P ≅ constantSheaf F ℓ ∅ b) {x : Classes P}
    (hx : c.mul (indexCharacter k i) x = c.mul (indexCharacter k j) x) : x = 0 := by
  refine (centralTorus k i).injective_mul c e (centralTorus_value hij) ?_
  have := c.mul_mul_apply (indexCharacter k i / indexCharacter k j) (indexCharacter k j) x
  rw [div_mul_cancel, hx, eq_comm, add_eq_right] at this
  rw [this, map_zero]

end Torus

/-- If the classes of the Tate twists are preserved by a homogeneous polynomial in Chern classes on
the source of a smooth map, then its value is an inverse image. -/
theorem QuotientStack.ChernClasses.exists_pull_eq_value [IsAlgClosed F] {S T : QuotientStack k}
    {φ : Map S T} (hφ : φ.IsSmooth) {ι : Type} (χ : ι → Character S) {f : MvPolynomial ι ℤ_[ℓ]}
    (d : ℕ) (h : ∀ (b : ℤ) (y : Classes (constantSheaf F ℓ (S := T) ∅ b)),
      ∃ y', Classes.pull @hφ _ y' = c.eval χ f (Classes.pull @hφ _ y)) :
    ∃ z : TwistClasses F ℓ T d, z.pull @hφ = c.value χ d f := by
  choose y hy using fun b ↦ h b (Classes.unit F ℓ T b)
  refine ⟨fun b b' _ ↦ y b b' (2 * d), funext fun b ↦ funext fun b' ↦ funext fun hb ↦ ?_⟩
  have h₁ := congrFun (congrFun (hy b) b') (2 * d)
  rw [Classes.pull_unit, ← c.comap_eval, Classes.comap_apply, Classes.pull_apply, extMap_refl] at h₁
  refine (extMap_apply ..).trans ?_
  rw [Ext.comp_assoc_of_third_deg_zero, h₁, Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id,
    Ext.mk₀_id_comp]
  rfl

end WebsterWilliamson
