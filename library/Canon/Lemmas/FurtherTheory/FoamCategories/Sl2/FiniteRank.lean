/-
The foams between two ladders are free of finite rank.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FoamBasis
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.HomSummand

/-!
# Finite rank of the groups of foams

When the parameter vanishes all the foams between two ladders form a free abelian group of finite
rank, and when it is free those of each degree do: the group is a summand of finitely many groups
of decorations of identity webs, which have bases of products of parameters and dots.

* `FurtherTheory.FreeFoam.exists_equiv_zero`: with vanishing parameter.
* `FurtherTheory.FreeFoam.exists_equiv_deg`: with free parameter, in each degree.
-/

open CategoryTheory PresentedBicategory FoamCat FoamCat.Sl2 Polynomial

noncomputable section

namespace FurtherTheory.FreeFoam

variable {m : ℕ}

/-- Finitely many additive integral functions on `N` detect the members of `I`. -/
def HasCoords (N I : Submodule ℤ (Cell m)) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (κ : N →+ (ι → ℤ)), ∀ c, κ c = 0 ↔ c.1 ∈ I

/-- Then a quotient of `N` by the members of `I` is free of finite rank. -/
theorem HasCoords.exists_equiv {N I : Submodule ℤ (Cell m)} (h : HasCoords N I) {A : Type*}
    [AddCommGroup A] {π : N →+ A} (hπ : Function.Surjective π) (h0 : ∀ c, π c = 0 ↔ c.1 ∈ I) :
    ∃ n : ℕ, Nonempty (A ≃+ (Fin n → ℤ)) := by
  obtain ⟨ι, _, κ, hκ⟩ := h
  have e : LinearMap.ker π.toIntLinearMap = LinearMap.ker κ.toIntLinearMap :=
    Submodule.ext fun c => (h0 c).trans (hκ c).symm
  exact ⟨_, ⟨(((π.toIntLinearMap.quotKerEquivOfSurjective hπ).symm.trans
    (Submodule.quotEquivOfEq _ _ e)).trans (κ.toIntLinearMap.quotKerEquivRange.trans
      (Module.finBasis ℤ _).equivFun)).toAddEquiv⟩⟩

/-- The same functions on a smaller group. -/
theorem HasCoords.mono {N N' I : Submodule ℤ (Cell m)} (h : HasCoords N I) (hN : N' ≤ N) :
    HasCoords N' I := by
  obtain ⟨ι, hι, κ, hκ⟩ := h
  exact ⟨ι, hι, κ.comp (Submodule.inclusion hN).toAddMonoidHom, fun c => hκ _⟩

/-- The functions on finitely many groups give such functions on a summand of their sum. -/
theorem hasCoords_of_summand {N I : Submodule ℤ (Cell m)} {κ : Type} [Fintype κ]
    {N' I' : κ → Submodule ℤ (Cell m)} {F G : κ → Cell m →+ Cell m}
    (hF : ∀ k, ∀ c ∈ N, F k c ∈ N' k) (hF' : ∀ k, ∀ c ∈ I, F k c ∈ I' k)
    (hG : ∀ k, ∀ c ∈ I' k, G k c ∈ I) (h : ∀ c ∈ N, ∑ k, G k (F k c) - c ∈ I)
    (hN : ∀ k, HasCoords (N' k) (I' k)) : HasCoords N I := by
  choose ι hι φ hφ using hN
  refine ⟨Σ k, ι k, inferInstance, AddMonoidHom.mk' (fun c i => φ i.1 ⟨F i.1 c, hF _ c c.2⟩ i.2)
    fun c c' => funext fun i => ?_, fun c => ⟨fun hc => ?_, fun hc => funext fun i => ?_⟩⟩
  · have : (⟨F i.1 (c + c' : N), hF _ _ (c + c').2⟩ : N' i.1) =
        ⟨F i.1 c, hF _ c c.2⟩ + ⟨F i.1 c', hF _ c' c'.2⟩ := Subtype.ext (map_add _ _ _)
    rw [this, map_add]
    rfl
  · have h' : ∑ k, G k (F k c) ∈ I := Submodule.sum_mem _ fun k _ =>
      hG k _ ((hφ k ⟨F k c, hF _ c c.2⟩).1 (funext fun i => congrFun hc ⟨k, i⟩))
    simpa using sub_mem h' (h c c.2)
  · exact congrFun ((hφ i.1 ⟨F i.1 c, hF _ c c.2⟩).2 (hF' _ c hc)) i.2

/-- Coordinates in a basis. -/
theorem IsFoamBasis.hasCoords {x : Option (Labels m)} {u v : List (Rung m)} {ι : Type} [Fintype ι]
    {r : ι → ℤ} {b : ι → Cell m} (h : IsFoamBasis x u v r b) :
    HasCoords (foamCells x u v) (zeroIdeal x u v) := by
  choose k hk using fun c : foamCells x u v => h.exists_sum c c.2
  have huniq : ∀ (c : foamCells x u v) k', c.1 - ∑ i, k' i • b i ∈ zeroIdeal x u v → k c = k' :=
    fun c k' h' => sub_eq_zero.1 (h.eq_zero _ (by
      simpa [sub_smul, Finset.sum_sub_distrib] using sub_mem h' (hk c)))
  refine ⟨ι, inferInstance, AddMonoidHom.mk' k fun c c' => huniq _ _ ?_, fun c =>
    ⟨fun hc => ?_, fun hc => huniq c 0 (by simpa using hc)⟩⟩
  · simpa [add_smul, Finset.sum_add_distrib, add_sub_add_comm] using add_mem (hk c) (hk c')
  · have hc' : k c = 0 := hc
    simpa [hc'] using hk c

/-- A power of the parameter times dots. -/
theorem param_pow_mul_dotProd_mem {x : Option (Labels m)} (n : ℕ) (S : Finset (Fin m)) :
    foamCell x [] .param [] ^ n * dotProd x (List.finRange m) S ∈
      degreePart (4 * n + 2 * (S.card : ℤ)) := by
  refine mul_mem_homogeneousPart ?_ (dotProd_mem_degreePart S)
  induction n with
  | zero => simpa using one_mem_homogeneousPart
  | succ n ih =>
    rw [pow_succ]
    refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart ih param_mem) ?_
    push_cast
    ring

/-- Coordinates of the decorations of one degree of an identity web, with free parameter. -/
theorem hasCoords_deg (ℓ : Labels m) (d : ℤ) :
    HasCoords (cellsDeg (some ℓ) [] [] d) (foamIdeal (some ℓ) [] []) := by
  choose f hf huniq using fun c : foamCells (some ℓ) [] [] => existsUnique_sum_dotProd c.2
  let inc : cellsDeg (some ℓ) [] [] d →ₗ[ℤ] foamCells (some ℓ) [] [] :=
    Submodule.inclusion inf_le_left
  refine ⟨Finset (Fin m) × Fin (d.toNat + 1), inferInstance,
    AddMonoidHom.mk' (fun c i => (f (inc c) i.1).coeff i.2) fun c c' => ?_, fun c =>
      ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · have e : f (inc (c + c')) = f (inc c) + f (inc c') := by
      refine (huniq _ _ ⟨fun S hS => ?_, ?_⟩).symm
      · by_contra h
        exact hS (by simp [not_not.1 fun h' => h ((hf (inc c)).1 S h'),
          not_not.1 fun h' => h ((hf (inc c')).1 S h')])
      · simpa [add_mul, Finset.sum_add_distrib, add_sub_add_comm] using
          add_mem (hf (inc c)).2 (hf (inc c')).2
    funext i
    rw [e, Pi.add_apply, coeff_add]
    rfl
  · have h := proj_mem_ideal Gen.degree
      (fun x u v ρ h _ => relations_homogeneous x u v ρ h) (hf (inc c)).2 d
    rw [map_sub, map_sum, Finset.sum_eq_zero, sub_zero] at h
    · rwa [Submodule.coe_inclusion, proj_of_mem (Submodule.mem_inf.1 c.2).2, if_pos rfl] at h
    intro S _
    rw [aeval_eq_sum_range, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [smul_mul_assoc, map_smul, proj_of_mem (param_pow_mul_dotProd_mem n S)]
    split_ifs with hn
    · have h0 : (f (inc c) S).coeff n = 0 := congrFun hc (S, ⟨n, by omega⟩)
      rw [h0, zero_smul]
    · exact smul_zero _
  · have hc' : (inc c).1 ∈ foamIdeal (some ℓ) [] [] := hc
    have e : f (inc c) = 0 := (huniq _ _ ⟨by simp, by simpa using hc'⟩).symm
    funext i
    change (f (inc c) i.1).coeff i.2 = 0
    rw [e, Pi.zero_apply, coeff_zero]

/-- The 2-morphisms of one degree are free of finite rank when finitely many functions detect the
combinations of this degree that vanish. -/
theorem HasCoords.exists_equiv_deg {R : Option (Labels m) → List (Rung m) → List (Rung m) →
      Set (Cell m)}
    (hR : ∀ x u v ρ, ρ ∈ R x u v → ρ ∈ foamCells x u v → ∃ n, ρ ∈ degreePart n)
    {a b : PresentedBicategory ℤ (Rung.act (m := m)) Gen.reg Gen.dom Gen.cod R} {f g : a ⟶ b}
    {d : ℤ} (h : HasCoords (cellsDeg a.as f.1 g.1 d)
      (ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod R a.as f.1 g.1)) :
    ∃ n : ℕ, Nonempty ((PresentedBicategory.grading Gen.degree hR).deg f g d ≃+ (Fin n → ℤ)) := by
  refine h.exists_equiv (π := AddMonoidHom.mk' (fun c => ⟨cell f g c.1 c.2.1,
    mk_mem_grading_deg Gen.degree hR _ c.2.2⟩) fun c c' => Subtype.ext (cell_add c.2.1 c'.2.1))
    (fun η => ?_) fun c => Subtype.ext_iff.trans cell_eq_zero_iff
  obtain ⟨c, hc, hd, e⟩ := (mem_grading_deg_iff Gen.degree hR).1 η.2
  exact ⟨⟨c, hc, hd⟩, Subtype.ext e⟩

/-- Finitely many functions detect the foams that vanish with the parameter. -/
theorem hasCoords_zero (x : Option (Labels m)) (u v : List (Rung m)) :
    HasCoords (foamCells x u v) (zeroIdeal x u v) := by
  obtain ⟨κ, _, ℓ, e, F, G, hF, hG, h⟩ := isDecorationSummand x u v
  exact hasCoords_of_summand (fun k _ hc => (hF k).mem_cells hc) (fun k _ hc => (hF k).mem_ideal hc)
    (fun k _ hc => (hG k).mem_ideal hc) (fun c hc => foamIdeal_le_zeroIdeal (h c hc))
    fun k => (isFoamBasis_dotProd (ℓ k)).hasCoords

/-- **With vanishing parameter** all the foams between two ladders are a free abelian group of
finite rank. -/
theorem exists_equiv_zero {a b : FoamZeroDiagrams m} (f g : a ⟶ b) :
    ∃ n : ℕ, Nonempty ((f ⟶ g) ≃+ (Fin n → ℤ)) :=
  (hasCoords_zero a.as f.1 g.1).exists_equiv (π := AddMonoidHom.mk' (fun c => cell f g c.1 c.2)
    fun c c' => cell_add c.2 c'.2) (fun η => let ⟨c, hc, e⟩ := exists_cell η; ⟨⟨c, hc⟩, e.symm⟩)
    fun _ => cell_eq_zero_iff

/-- So are those of each degree. -/
theorem exists_equiv_zero_deg {a b : FoamZeroDiagrams m} (f g : a ⟶ b) (d : ℤ) :
    ∃ n : ℕ, Nonempty (Bicategory.Grading.deg f g d ≃+ (Fin n → ℤ)) :=
  ((hasCoords_zero a.as f.1 g.1).mono inf_le_left).exists_equiv_deg
    fun x u v ρ h _ => relationsZero_homogeneous x u v ρ h

/-- **With free parameter** the foams of each degree between two ladders are a free abelian group
of finite rank. -/
theorem exists_equiv_deg {a b : FoamDiagrams m} (f g : a ⟶ b) (d : ℤ) :
    ∃ n : ℕ, Nonempty (Bicategory.Grading.deg f g d ≃+ (Fin n → ℤ)) := by
  obtain ⟨κ, _, ℓ, e, F, G, hF, hG, h⟩ := isDecorationSummand a.as f.1 g.1
  have hN : HasCoords (cellsDeg a.as f.1 g.1 d) (foamIdeal a.as f.1 g.1) :=
    hasCoords_of_summand (N' := fun k => cellsDeg (some (ℓ k)) [] [] (d + e k))
      (fun k _ hc => ⟨(hF k).mem_cells hc.1, (hF k).mem_degreePart hc.2⟩)
      (fun k _ hc => (hF k).mem_ideal hc) (fun k _ hc => (hG k).mem_ideal hc)
      (fun c hc => h c hc.1) fun k => hasCoords_deg (ℓ k) (d + e k)
  exact hN.exists_equiv_deg fun x u v ρ h _ => relations_homogeneous x u v ρ h

end FurtherTheory.FreeFoam
