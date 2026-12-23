import Canon.LanglandsStatement.Satake.DeterminantClass
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.LineCharts
import Canon.Lemmas.ClassicalLanglands.ChernClass.TwoCharts
import Canon.Lemmas.LanglandsStatement.Satake.SubspaceLine

/-!
# The determinant class on the lines in a plane

For a realisation by a single matrix of size one the ambient of level one is two points and a
projective line. On the two affine charts of the line the frames of the line `det V` differ by
the coordinate, so the class is not zero.

* `LanglandsStatement.MatrixRealisation.determinantClass_ne_zero_of_size_eq_one`: the result.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace ClassicalLanglands
  DerivedGeometry

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (j : Fin ρ.count) (N : ℕ)

attribute [local instance] isOpenImmersion_factorInjection sectionsAlgebra

/-- With one representation the projection to its factor is an isomorphism. -/
theorem isIso_factorProjection (hall : ∀ i, i = j) : IsIso (ρ.factorProjection j N) := by
  let : Unique (Fin ρ.count) := ⟨⟨j⟩, hall⟩
  let f := fun i : Fin ρ.count => latticeFactor k (ρ.Slots i N)
  have : IsIso (Pi.π f j) := by
    rw [show Pi.π f j = (productUniqueIso f).hom from (productUniqueIso_hom f).symm]
    infer_instance
  exact inferInstanceAs (IsIso ((Over.forget _).map (Pi.π f j)))

/-- Moving functions from a chart of a factor respects scalars. -/
theorem pullFun_baseHom (d : Fin (Fintype.card (ρ.Slots j N) + 1))
    (D : (Grassmannian.scheme k (ρ.Slots j N) d).Opens) (c : k) :
    pullFun (ρ.factorProjection j N) (ρ.factorInjection j N d) D
        (baseHom (Grassmannian.toBase k (ρ.Slots j N) d) D c) =
      algebraMap k Γ((ρ.latticeAmbient N k).left,
        ρ.factorProjection j N ⁻¹ᵁ (ρ.factorInjection j N d ''ᵁ D)) c := by
  let e := ρ.factorInjection j N d
  let q := (latticeFactor k (ρ.Slots j N)).hom
  have he : e ≫ q = Grassmannian.toBase k (ρ.Slots j N) d :=
    Sigma.ι_desc (fun d : Fin (Fintype.card (ρ.Slots j N) + 1) =>
      (grassmannianScheme k (ρ.Slots j N) d).hom) d
  have h1 : (e.appIso D).inv (baseHom (Grassmannian.toBase k (ρ.Slots j N) d) D c) =
      baseHom q (e ''ᵁ D) c := by
    rw [← he, ← baseHom_comp e q (V := D) (U := e ''ᵁ D) (e.preimage_image_eq D).ge c,
      ← Scheme.Hom.appIso_hom', Iso.hom_inv_id_apply]
  show (ρ.factorProjection j N).app _ ((e.appIso D).inv _) = _
  rw [h1, Scheme.Hom.app_eq_appLE, baseHom_comp (ρ.factorProjection j N) q le_rfl c,
    show ρ.factorProjection j N ≫ q = (ρ.latticeAmbient N k).hom from Over.w _]
  rfl

variable {j N} in
/-- Over a chart of the lines in a plane the ambient with one representation is an affine line. -/
theorem exists_lineChart [IsIso (ρ.factorProjection j N)]
    (h : 1 < Fintype.card (ρ.Slots j N) + 1) {i₀ i₁ : ρ.Slots j N} (hne : i₁ ≠ i₀)
    (htwo : ∀ i, i = i₀ ∨ i = i₁) :
    IsAffineOpen (ρ.ambientChart j N ⟨⟨⟨1, h⟩⟩, fun _ => i₀⟩) ∧
      ∃ eU : Polynomial k ≃ₐ[k]
          Γ((ρ.latticeAmbient N k).left, ρ.ambientChart j N ⟨⟨⟨1, h⟩⟩, fun _ => i₀⟩),
        eU Polynomial.X = pullFun (ρ.factorProjection j N) (ρ.factorInjection j N ⟨1, h⟩) _
          (pluckerRatio k (ρ.Slots j N) 1 (fun _ => i₀) fun _ => i₁) := by
  classical
  let J : Fin 1 → ρ.Slots j N := fun _ => i₀
  let 𝒜 := Grassmannian.grading k (ρ.Slots j N) 1
  let D := pluckerChart k (ρ.Slots j N) 1 J
  let π := ρ.factorProjection j N
  let e := ρ.factorInjection j N ⟨1, h⟩
  have hD : IsAffineOpen D :=
    Proj.isAffineOpen_basicOpen 𝒜 _ (Grassmannian.coordinate_mem_grading J) one_pos
  refine ⟨(hD.image_of_isOpenImmersion e).preimage_of_isIso π, ?_⟩
  let pull := RingEquiv.ofBijective (pullFun π e D)
    (ConcreteCategory.bijective_of_isIso ((e.appIso D).inv ≫ π.app (e ''ᵁ D)))
  let aw := (Proj.basicOpenIsoAway 𝒜 (Grassmannian.coordinate J)
    (Grassmannian.coordinate_mem_grading J) one_pos).commRingCatIsoToRingEquiv
  refine ⟨AlgEquiv.ofRingEquiv
    (f := ((Grassmannian.lineChartEquiv (k := k) hne htwo).toRingEquiv.trans aw).trans pull) fun c => ?_, ?_⟩
  · show pullFun π e D (Proj.awayToSection 𝒜 _ (Grassmannian.lineChartEquiv (k := k) hne htwo _)) = _
    rw [AlgEquiv.commutes, ← Grassmannian.baseHom_chart]
    exact ρ.pullFun_baseHom j N ⟨1, h⟩ D c
  · show pullFun π e D (Proj.awayToSection 𝒜 _ (Grassmannian.lineChartEquiv (k := k) hne htwo _)) = _
    rw [Grassmannian.lineChartEquiv_X]
    rfl

variable [CharZero k]

/-- For a realisation by one matrix of size one the determinant class of level one is not zero. -/
theorem determinantClass_ne_zero_of_size_eq_one (hall : ∀ i, i = j) (hsize : ρ.size j = 1) :
    ρ.determinantClass j 1 ≠ 0 := by
  have := ρ.isIso_factorProjection j 1 hall
  have h : 1 < Fintype.card (ρ.Slots j 1) + 1 := by simp [hsize]
  let i₀ : ρ.Slots j 1 := ⟨(⟨0, hsize ▸ one_pos⟩, 0)⟩
  let i₁ : ρ.Slots j 1 := ⟨(⟨0, hsize ▸ one_pos⟩, 1)⟩
  have hne : i₁ ≠ i₀ := fun e => by simpa [i₀, i₁] using congrArg (fun x => x.down.2.1) e
  have htwo : ∀ i : ρ.Slots j 1, i = i₀ ∨ i = i₁ := by
    rintro ⟨⟨x, y⟩⟩
    obtain rfl : x = ⟨0, hsize ▸ one_pos⟩ := Fin.ext (by have := x.2; omega)
    fin_cases y
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨hUaff, eU, heU⟩ := ρ.exists_lineChart h hne htwo
  obtain ⟨hVaff, eV, heV⟩ := ρ.exists_lineChart h hne.symm fun i => (htwo i).symm
  let a : ρ.ChartIndex j 1 := ⟨⟨⟨1, h⟩⟩, fun _ => i₀⟩
  let b : ρ.ChartIndex j 1 := ⟨⟨⟨1, h⟩⟩, fun _ => i₁⟩
  let X := ρ.latticeAmbient 1 k
  let π := ρ.factorProjection j 1
  let e := ρ.factorInjection j 1 ⟨1, h⟩
  let hone := ρ.determinantCocycle_self j 1
  let hmul := ρ.determinantCocycle_mul j 1
  let cU : Frame (ρ.subspaceLine j 1) ⊤ := Frame.mk ⟨_, hUaff⟩ le_top
    (cocycleFrame (g := ρ.determinantCocycle j 1) hmul a) (isFrame_cocycleFrame (X := X) hone hmul a)
  let cV : Frame (ρ.subspaceLine j 1) ⊤ := Frame.mk ⟨_, hVaff⟩ le_top
    (cocycleFrame (g := ρ.determinantCocycle j 1) hmul b) (isFrame_cocycleFrame (X := X) hone hmul b)
  let W : X.left.affineOpens := ⟨X.left.basicOpen (eU Polynomial.X), hUaff.basicOpen _⟩
  have hWU : W.1 ≤ ρ.ambientChart j 1 a := X.left.basicOpen_le _
  have hWV : W.1 ≤ ρ.ambientChart j 1 b := by
    show X.left.basicOpen (eU Polynomial.X) ≤ _
    rw [heU]
    show X.left.basicOpen (π.app _ ((e.appIso _).inv _)) ≤ _
    rw [← Scheme.preimage_basicOpen, ← Scheme.image_basicOpen]
    refine π.preimage_mono (e.image_mono ?_)
    exact (Grassmannian.basicOpen_chartRatio _ _).trans_le inf_le_right
  have hab : restrictFun (le_inf hWU hWV) (ρ.determinantCocycle j 1 a b) =
      restrictSections X hWU (eU Polynomial.X) := by
    rw [heU]
    simp only [determinantCocycle, dite_true, a, b]
    exact restrictFun_restrictFun _ _ _
  have hba : restrictFun (le_inf hWV hWU) (ρ.determinantCocycle j 1 b a) =
      restrictSections X hWV (eV Polynomial.X) := by
    rw [heV]
    simp only [determinantCocycle, dite_true, a, b]
    exact restrictFun_restrictFun _ _ _
  have hst : restrictSections X hWV (eV Polynomial.X) * restrictSections X hWU (eU Polynomial.X) =
      1 := by
    rw [← hab, ← hba, ← hmul a b a W.1 hWU hWV hWU, hone, map_one]
  let g : Γ(X.left, W.1)ˣ := ⟨restrictSections X hWV (eV Polynomial.X),
    restrictSections X hWU (eU Polynomial.X), hst, (mul_comm _ _).trans hst⟩
  rw [ρ.determinantClass_eq]
  refine chernClass_ne_zero_of_two_charts (ρ.hasFrames_subspaceLine j 1) cU cV eU eV W rfl hWU
    hWV hst g ?_ 1 (-1) one_ne_zero (by norm_num) 0 1 (by norm_num) ?_
  · refine Subtype.ext (funext fun l => ?_)
    show restrictFun _ (ρ.determinantCocycle j 1 b l) =
      restrictFun _ (restrictSections X hWV (eV Polynomial.X)) *
        restrictFun _ (ρ.determinantCocycle j 1 a l)
    rw [← hba, restrictFun_restrictFun, mul_comm]
    exact hmul b a l (W.1 ⊓ ρ.ambientChart j 1 l) (inf_le_left.trans hWV) (inf_le_left.trans hWU)
      inf_le_right
  · rw [pow_one, pow_zero, mul_one, map_one]
    exact hst

end LanglandsStatement.MatrixRealisation

end
