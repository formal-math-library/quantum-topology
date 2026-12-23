import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.Lemmas.DefectTQFT.RTDefect.SuspensionSphere
import Canon.Lemmas.SimplicialComplex.StellarMove
import Canon.Lemmas.StateSum.Examples
import Canon.Lemmas.StateSum.StellarSphere
import Canon.Lemmas.Triangulation.FundamentalOrientation
import Canon.Lemmas.Triangulation.NegSigns
import Canon.Lemmas.Triangulation.PositiveOrderings
import Canon.Lemmas.Triangulation.TopSimplices

/-!
# The three-sphere triangulated with six vertices

The suspension of the boundary of a tetrahedron triangulates the 3-sphere, a cobordism between
empty surfaces, by the stellar subdivision of the boundary of the 4-simplex.  Four of its vertices
are on an odd number of edges, so that signs of the edges do not cancel in a state sum.

* `FurtherTheory.eq_or_eq_stellarSphere`: the complex has two orientations, exchanged with the two
  poles.
* `FurtherTheory.labelSum_stellarSphere_of_isOrientation`: they have one state sum for a finite
  abelian group and a sign character.
* `FurtherTheory.suspendedSphere`: the triangulation.
* `FurtherTheory.suspendedSphereOrientation`: the signs of its tetrahedra.
-/

open CategoryTheory PreAbstractSimplicialComplex
open scoped Manifold

universe v'

noncomputable section

namespace FurtherTheory

/-- The signs of the eight tetrahedra in an orientation are those of the standard one or all
opposite to them. -/
theorem stellarTet_mem_iff {P : Set (Fin 4 → Fin 6)}
    (hP : stellarSphere.IsOrientation P) (i : Fin 8) :
    (stellarTet i).toFun ∈ P ↔
      ((stellarTet i).toFun ∈ stellarSphereOrientation ↔ (stellarTet 0).toFun ∈ P) := by
  let t : Fin 8 → Fin 4 → Fin 6 := fun i => ![(stellarTetVertices i).1, (stellarTetVertices i).2.1,
    (stellarTetVertices i).2.2.1, (stellarTetVertices i).2.2.2]
  have step : ∀ (i j : Fin 8) (l : Fin 4), t i l ≠ t j l → (∀ m, m ≠ l → t i m = t j m) →
      ((stellarTet i).toFun ∈ P ↔ (stellarTet j).toFun ∉ P) := fun i j l h1 h2 =>
    hP.mem_iff_notMem_of_eq_off (stellarTet i).toFun_injective
      ((stellarTet i).image_toFun ▸ (stellarTet i).verts_mem) (stellarTet j).toFun_injective
      ((stellarTet j).image_toFun ▸ (stellarTet j).verts_mem) l h1 h2
  have h1 := step 0 1 3 (by decide) (by decide)
  have h2 := step 0 2 0 (by decide) (by decide)
  have h3 := step 2 3 3 (by decide) (by decide)
  have h4 := step 2 4 1 (by decide) (by decide)
  have h5 := step 4 5 3 (by decide) (by decide)
  have h6 := step 4 6 2 (by decide) (by decide)
  have h7 := step 6 7 3 (by decide) (by decide)
  rw [stellarTet_toFun_mem]
  generalize hq : (fun i : Fin 8 => (stellarTet i).toFun ∈ P) = q
  have e : ∀ i, (stellarTet i).toFun ∈ P ↔ q i := fun i => iff_of_eq (congrFun hq i)
  rw [e, e] at h1 h2 h3 h4 h5 h6 h7 ⊢
  by_cases h : q 0 <;> fin_cases i <;> simp_all

/-- Two orientations of the subdivided 3-sphere that agree on one tetrahedron are equal. -/
theorem eq_of_stellarTet {P R : Set (Fin 4 → Fin 6)}
    (hP : stellarSphere.IsOrientation P) (hR : stellarSphere.IsOrientation R)
    (h : (stellarTet 0).toFun ∈ P ↔ (stellarTet 0).toFun ∈ R) : P = R := by
  have key : ∀ {A B : Set (Fin 4 → Fin 6)}, stellarSphere.IsOrientation A →
      stellarSphere.IsOrientation B → ((stellarTet 0).toFun ∈ A ↔ (stellarTet 0).toFun ∈ B) →
      A ⊆ B := fun {A B} hA hB hAB v hv => by
    obtain ⟨hinj, hf⟩ := hA.1 v hv
    have hex : ∃ i, Finset.univ.image v = (stellarTet i).verts := by
      have h4 := card_image_of_injective_ordering hinj
      obtain ⟨-, h0, h5⟩ := mem_faces_stellarSphere.1 hf
      generalize Finset.univ.image v = s at h0 h5 h4
      revert s
      show ∀ s : Finset (Fin 6), ¬ {0, 1, 2, 3} ⊆ s → ¬ {4, 5} ⊆ s → s.card = 4 →
        ∃ i : Fin 8, s = {(stellarTetVertices i).1, (stellarTetVertices i).2.1,
          (stellarTetVertices i).2.2.1, (stellarTetVertices i).2.2.2}
      decide
    obtain ⟨i, hi⟩ := hex
    obtain ⟨π, rfl⟩ := exists_perm_comp_eq hinj ((stellarTet i).image_toFun.trans hi.symm)
    have hm := (stellarTet i).image_toFun ▸ (stellarTet i).verts_mem
    rw [hB.comp_perm_mem_iff (stellarTet i).toFun_injective hm π, stellarTet_mem_iff hB, ← hAB,
      ← stellarTet_mem_iff hA]
    exact (hA.comp_perm_mem_iff (stellarTet i).toFun_injective hm π).1 hv
  exact (key hP hR h).antisymm (key hR hP h.symm)

/-- The subdivided 3-sphere is symmetric in its two poles. -/
theorem stellarSphere_map_swap : stellarSphere.map (Equiv.swap 4 5) = stellarSphere := by
  have key : ∀ s : Finset (Fin 6), (s.Nonempty ∧ ¬ {0, 1, 2, 3} ⊆ s ∧ ¬ {4, 5} ⊆ s) →
      ((s.image (Equiv.swap 4 5)).Nonempty ∧ ¬ {0, 1, 2, 3} ⊆ s.image (Equiv.swap 4 5) ∧
        ¬ {4, 5} ⊆ s.image (Equiv.swap 4 5)) := by decide
  ext s
  show s ∈ (stellarSphere.map (Equiv.swap 4 5)).faces ↔ s ∈ stellarSphere.faces
  rw [mem_faces_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact mem_faces_stellarSphere.2 (key t (mem_faces_stellarSphere.1 ht))
  · refine fun hs => ⟨s.image (Equiv.swap 4 5),
      mem_faces_stellarSphere.2 (key s (mem_faces_stellarSphere.1 hs)), ?_⟩
    rw [Finset.image_image, show Equiv.swap (4 : Fin 6) 5 ∘ Equiv.swap 4 5 = id from
      funext fun _ => Equiv.swap_apply_self _ _ _, Finset.image_id]

/-- **Two orientations.**  Every orientation of the subdivided 3-sphere is the standard one or its
image under the exchange of the poles. -/
theorem eq_or_eq_stellarSphere {P : Set (Fin 4 → Fin 6)}
    (hP : stellarSphere.IsOrientation P) : P = stellarSphereOrientation ∨
      P = (fun v => Equiv.swap 4 5 ∘ v) '' stellarSphereOrientation := by
  by_cases h : (stellarTet 0).toFun ∈ P
  · exact Or.inl (eq_of_stellarTet hP isOrientation_stellarSphere
      (iff_of_true h ((stellarTet_toFun_mem 0).2 (by decide))))
  · have hs := isOrientation_stellarSphere.map (Equiv.injective (Equiv.swap (4 : Fin 6) 5))
    rw [stellarSphere_map_swap] at hs
    refine Or.inr (eq_of_stellarTet hP hs (iff_of_false h ?_))
    rintro ⟨v, hv, h⟩
    have h1 : v = (stellarTet 1).toFun := by
      funext i
      have h2 : Equiv.swap (4 : Fin 6) 5 (v i) = (stellarTet 0).toFun i := congrFun h i
      rw [Equiv.swap_apply_eq_iff] at h2
      rw [h2]
      fin_cases i <;> decide
    rw [h1, stellarTet_toFun_mem] at hv
    revert hv
    decide

section Signs

open StateSum

variable {G : Type*} [AddCommGroup G] {k : Type*} [Field k]

open Classical in
/-- For a character with values `±1` the product of the weights of the tetrahedra does not depend
on the orientation. -/
theorem finprod_tetScalar_eq_of_isOrientation (κ : G → k) (hκ : ∀ u v, κ (u - v) = κ u * κ v)
    (gp gn : TetWeights k G Unit)
    (hgp : ∀ a b c d' e f i0 i1 i2 i3, gp a b c d' e f i0 i1 i2 i3 =
      if f = d' + b ∧ b = c + a ∧ d' + c = e ∧ e + a = f then κ e else 0)
    (hgn : ∀ a b c d' e f i0 i1 i2 i3, gn a b c d' e f i0 i1 i2 i3 =
      if e = d' + c ∧ f = e + a ∧ d' + b = f ∧ c + a = b then κ b else 0)
    {P : Set (Fin 4 → Fin 6)} (hP : stellarSphere.IsOrientation P) (C : Fin 6 → G)
    (s : stellarSphere.OrdTriangle → Unit) :
    ∏ᶠ σ, tetScalar gp gn P (differenceLabel stellarSphere C) s σ =
      ∏ᶠ σ, tetScalar gp gn stellarSphereOrientation (differenceLabel stellarSphere C) s σ := by
  by_cases h0 : (stellarTet 0).toFun ∈ P
  · refine finprod_congr fun σ => ?_
    obtain ⟨i, rfl⟩ := stellarTet_bijective.surjective σ
    have h := stellarTet_mem_iff hP i
    rw [iff_true_right h0] at h
    simp only [tetScalar_differenceLabel κ gp gn hκ hgp hgn, h]
  · rw [finprod_tetScalar_stellarSphere κ gp gn hκ hgp hgn, ← finprod_comp stellarTet
      stellarTet_bijective, finprod_eq_prod_of_fintype, Fin.prod_univ_eight]
    simp only [tetScalar_differenceLabel κ gp gn hκ hgp hgn]
    have m : ∀ i, (stellarTet i).toFun ∈ P ↔ ¬ (i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 7) := fun i => by
      rw [stellarTet_mem_iff hP i, stellarTet_toFun_mem, iff_false_right h0]
    rw [if_neg fun h => absurd ((m 0).1 h) (by decide), if_pos ((m 1).2 (by decide)),
      if_pos ((m 2).2 (by decide)), if_neg fun h => absurd ((m 3).1 h) (by decide),
      if_neg fun h => absurd ((m 4).1 h) (by decide), if_pos ((m 5).2 (by decide)),
      if_pos ((m 6).2 (by decide)), if_neg fun h => absurd ((m 7).1 h) (by decide)]
    show κ (C 3) * κ (C 1) * (κ (C 5) * κ (C 2)) * (κ (C 4) * κ (C 2)) * (κ (C 3) * κ (C 0)) *
      (κ (C 3) * κ (C 0)) * (κ (C 5) * κ (C 1)) * (κ (C 4) * κ (C 1)) * (κ (C 2) * κ (C 0)) = _
    ring

open Classical in
/-- For the signs of a character the state sum does not depend on the orientation. -/
theorem combSum_stellarSphere_of_isOrientation [Finite G] (κ δ : G → k)
    (hκ : ∀ u v, κ (u + v) = κ u * κ v) (hκ2 : ∀ u, κ u * κ u = 1)
    (hδ : ∀ u v, δ (u + v) = δ u * δ v) (hδ2 : ∀ u, δ u * δ u = 1) (gp gn : TetWeights k G Unit)
    (hgp : ∀ a b c d' e f i0 i1 i2 i3, gp a b c d' e f i0 i1 i2 i3 =
      if f = d' + b ∧ b = c + a ∧ d' + c = e ∧ e + a = f then κ e else 0)
    (hgn : ∀ a b c d' e f i0 i1 i2 i3, gn a b c d' e f i0 i1 i2 i3 =
      if e = d' + c ∧ f = e + a ∧ d' + b = f ∧ c + a = b then κ b else 0)
    {P : Set (Fin 4 → Fin 6)} (hP : stellarSphere.IsOrientation P) :
    combSum δ gp gn stellarSphere P = (Nat.card G : k) ^ 2 * (∑ᶠ g, κ g * δ g) ^ 3 := by
  have hsub : ∀ u v, κ (u - v) = κ u * κ v := fun u v =>
    calc κ (u - v) = κ (u - v) * (κ v * κ v) := by rw [hκ2, mul_one]
      _ = κ (u - v + v) * κ v := by rw [hκ, mul_assoc]
      _ = κ u * κ v := by rw [sub_add_cancel]
  have hedge : ∀ i : Fin 5, ({0, i.succ} : Finset (Fin 6)) ∈ stellarSphere.faces := by
    simp only [mem_faces_stellarSphere]
    decide
  have hcone : ∀ e : stellarSphere.OrdEdge, 0 < e.1.1 →
      ∃ σ : stellarSphere.OrdTetrahedron, σ.1.1 = 0 ∧
        ((σ.1.2.1 = e.1.1 ∧ σ.1.2.2.1 = e.1.2) ∨ (σ.1.2.1 = e.1.1 ∧ σ.1.2.2.2 = e.1.2) ∨
          (σ.1.2.2.1 = e.1.1 ∧ σ.1.2.2.2 = e.1.2)) := by
    rintro ⟨⟨x, y⟩, hxy, hf⟩ hx
    rw [mem_faces_stellarSphere] at hf
    have key : ∀ x y : Fin 6, x < y → (¬ ({0, 1, 2, 3} : Finset (Fin 6)) ⊆ {x, y} ∧
        ¬ ({4, 5} : Finset (Fin 6)) ⊆ {x, y}) → 0 < x →
        ∃ i : Fin 8, (stellarTetVertices i).1 = 0 ∧
          (((stellarTetVertices i).2.1 = x ∧ (stellarTetVertices i).2.2.1 = y) ∨
            ((stellarTetVertices i).2.1 = x ∧ (stellarTetVertices i).2.2.2 = y) ∨
            ((stellarTetVertices i).2.2.1 = x ∧ (stellarTetVertices i).2.2.2 = y)) := by
      decide
    obtain ⟨i, hi⟩ := key x y hxy hf.2 hx
    exact ⟨stellarTet i, hi⟩
  rw [← combSum_stellarSphere κ δ hκ hκ2 hδ hδ2 gp gn hgp hgn,
    combSum_eq_finsum_differenceLabel κ gp gn _ P hedge hcone δ hgp hgn,
    combSum_eq_finsum_differenceLabel κ gp gn _ _ hedge hcone δ hgp hgn]
  exact finsum_congr fun c => congrArg₂ (· * ·)
    (finprod_tetScalar_eq_of_isOrientation κ hsub gp gn hgp hgn hP _ _) rfl

end Signs

section Pointed

open TensorCat TensorCat.Pointed

attribute [local instance] finite_hom

/-- The sum over the labellings by the objects of all degrees does not depend on the orientation
either. -/
theorem labelSum_stellarSphere_of_isOrientation {G : Type*} [AddCommGroup G] [Finite G] {k : Type*}
    [Field k] {b : Bicharacter G k} (κ : G → kˣ) (hκ : ∀ g h, κ (g + h) = κ g * κ h)
    (h2 : ∀ g, κ g * κ g = 1) (δ : G → k) (hδ : ∀ g h, δ (g + h) = δ g * δ h)
    (hδ2 : ∀ g, δ g * δ g = 1) {P : Set (Fin 4 → Fin 6)} (hP : stellarSphere.IsOrientation P) :
    letI := pivotalOfCharacter (b := b) κ hκ
    StateSum.labelSum
        (StateSum.familyModel (StateSum.scalarTraceForm k) (fun g : G => (⟨g⟩ : Pointed b)))
        δ stellarSphere P = (Nat.card G : k) ^ 2 * (∑ᶠ g, (κ g : k) * δ g) ^ 3 := by
  let _ := pivotalOfCharacter (b := b) κ hκ
  rw [StateSum.labelSum_familyModel (StateSum.scalarTraceForm k)
    (fun g : G => (⟨g⟩ : Pointed b)) _ _ (isDualPair_splitHom_fuseHom κ hκ)
    isSingularManifold_stellarSphere hP]
  exact combSum_stellarSphere_of_isOrientation (fun g => (κ g : k)) δ
    (fun g h => by rw [hκ, Units.val_mul]) (fun g => by rw [← Units.val_mul, h2, Units.val_one])
    hδ hδ2 _ _ (fun _ _ _ _ _ _ _ _ _ _ => labelModel_gp κ hκ ..)
    (fun _ _ _ _ _ _ _ _ _ _ => labelModel_gn κ hκ ..) hP

end Pointed

open DefectTQFT DefectTQFT.SphereCobordism

/-- The triangulation of the sphere as the suspension of the boundary of a tetrahedron. -/
def suspendedSphere : TriangulationB Sphere :=
  RTDefect.SuspensionSphere.triangulation

theorem isOfClass_suspendedSphere : suspendedSphere.IsOfClass (𝓡∂ 3) 1 :=
  RTDefect.SuspensionSphere.isRadial.isOfClass_triangulation

/-- Its complex is the subdivided boundary of the 4-simplex. -/
theorem complex_suspendedSphere :
    suspendedSphere.complex.toPreAbstractSimplicialComplex = stellarSphere := by
  ext s
  exact mem_faces_stellarSphere.symm

theorem exists_isFundamental_suspendedSphere : ∃ o : suspendedSphere.Orientation 3,
    o.IsFundamental orientation :=
  isOfClass_suspendedSphere.exists_orientation_isFundamental orientation finrank_euclideanSpace_fin

/-- The signs of its tetrahedra. -/
def suspendedSphereOrientation : suspendedSphere.Orientation 3 :=
  exists_isFundamental_suspendedSphere.choose

/-- The orderings positive for the opposite signs are an orientation of the complex. -/
theorem isOrientation_suspendedSphere :
    stellarSphere.IsOrientation suspendedSphereOrientation.negSigns.positiveOrderings := by
  have h := suspendedSphereOrientation.negSigns.isOrientation_positiveOrderings
    (complex_suspendedSphere ▸ isSingularManifold_stellarSphere)
  rwa [complex_suspendedSphere] at h

variable {X : Type v'} [TopologicalSpace X] (x : X)

theorem isFundamentalCycle_suspendedSphere : Manifold.IsFundamentalCycle
    (xCobordism x).orientation.toOrientation
    (suspendedSphere.signedChain suspendedSphereOrientation.sign) := by
  show Manifold.IsFundamentalCycle (ofOrientation orientation).toOrientation _
  rw [toOrientation_ofOrientation]
  exact suspendedSphereOrientation.isFundamentalCycle_singularChain_iff.2
    exists_isFundamental_suspendedSphere.choose_spec

end FurtherTheory

end
