import Canon.Lemmas.LanglandsSatake.ExternalProduct.Generated
import Canon.Lemmas.LanglandsSatake.ExternalProduct.FrameProduct
import Canon.Lemmas.LanglandsSatake.InverseImage.TransferLift

/-!
# The universal property of the external product

Two pairings have values that differ by the same rule under vector fields, so a map of stalks that
is linear over the functions and takes the values of one to those of the other commutes with all
operators. On the stalks `(O_z ⊗ M_x) ⊗ (O_z ⊗ N_y)` of the external product a pairing gives such
a map. Hence the sections `m ⊠ n` are the universal pairing.

## Main results

* `LanglandsSatake.exists_hom_of_pairings`
* `LanglandsSatake.isExternalProduct_externalPairing`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands
open scoped TensorProduct

open ClassicalLanglands.DerivedTensor (stalkObj moduleGerm)

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] {p : Z ⟶ X} {q : Z ⟶ Y}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E E' : SheafOfModules.{u} (differentialOperatorSheaf Z)}

omit [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] in
/-- The values of two pairings differ by the same rule under a coordinate derivation near a
point, so a map of stalks linear over the functions that takes the values of one to those of the
other takes their derivatives there too. -/
theorem map_stalkOp_pairing (φ : DModulePairing p q M N E) (ψ : DModulePairing p q M N E')
    {z : Z.left} (G : stalkObj E.val z →+ stalkObj E'.val z)
    (hsmul : ∀ r t, G (stalkCoeff Z z r • t) = stalkCoeff Z z r • G t)
    (hG : ∀ (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V)
      (hz : z ∈ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V),
      G (moduleGerm E.val _ z hz (φ.app U V m n)) = moduleGerm E'.val _ z hz (ψ.app U V m n))
    {W : Z.left.Opens} (hW : IsAffineOpen W) {d : ℕ}
    (c : CoordinateSystem k Γ(Z.left, W) (Fin d)) (hzW : z ∈ W) (i : Fin d)
    {A : X.left.Opens} (hA : IsAffineOpen A) {r : ℕ}
    (a : CoordinateSystem k Γ(X.left, A) (Fin r)) {B : Y.left.Opens} (hB : IsAffineOpen B) {s : ℕ}
    (b : CoordinateSystem k Γ(Y.left, B) (Fin s)) (m : DSections M A) (n : DSections N B)
    (hzAB : z ∈ p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B) :
    G (stalkOp Z hW c hzW i • moduleGerm E.val _ z hzAB (φ.app A B m n)) =
      stalkOp Z hW c hzW i • moduleGerm E'.val _ z hzAB (ψ.app A B m n) := by
  let T : Z.left.Opens := p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ⊓ W
  have hzT : z ∈ T := ⟨hzAB, hzW⟩
  have hT : T ≤ p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B := inf_le_left
  have hv := isVectorField_restrictOperators_op hW c (inf_le_right : T ≤ W) i
  have hm := representsDerivative_restrict_coord M hA a le_rfl m
  have hn := representsDerivative_restrict_coord N hB b le_rfl n
  have key : ∀ {F : SheafOfModules.{u} (differentialOperatorSheaf Z)} (w : DSections F T)
      (e : DSections F (p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B)),
      operatorSMul F (restrictOperators Z (inf_le_right : T ≤ W)
          ((differentialFrameOn Z hW c).op i)) (restrictDSection F hT e) = w →
        stalkOp Z hW c hzW i • moduleGerm F.val _ z hzAB e = moduleGerm F.val T z hzT w :=
    fun {F} w e h => by
      subst h
      refine Eq.trans ?_ (DerivedTensor.moduleGerm_smul hzT _ _).symm
      exact congrArg₂ (fun (Q : OperatorStalk Z z) t => Q • t)
        (operatorGerm_restrict Z z hzW (inf_le_right : T ≤ W) hzT _).symm
        (DerivedTensor.moduleGerm_res hT hzT _).symm
  rw [key _ _ (φ.app_derivative A B m n _ _ _ _ hm hn T hT _ hv),
    key _ _ (ψ.app_derivative A B m n _ _ _ _ hm hn T hT _ hv)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [moduleGerm_functionSMul E hzT, moduleGerm_functionSMul E' hzT, hsmul]
  refine congrArg (stalkCoeff Z z _ • ·) ?_
  induction j using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    exact (congrArg G (DerivedTensor.moduleGerm_res hT hzT _)).trans
      ((hG A B _ _ _).trans (DerivedTensor.moduleGerm_res hT hzT _).symm)
  | right j =>
    simp only [Fin.append_right]
    exact (congrArg G (DerivedTensor.moduleGerm_res hT hzT _)).trans
      ((hG A B _ _ _).trans (DerivedTensor.moduleGerm_res hT hzT _).symm)

/-- **Maps between the targets of two pairings**: when the values of `φ` generate, a map of stalks
linear over the functions that takes them to those of `ψ` is given by a map of D-modules. -/
theorem exists_hom_of_pairings (φ : DModulePairing p q M N E) (ψ : DModulePairing p q M N E')
    (hgen : IsGeneratedBy E (pairingSections φ Set.univ Set.univ))
    (G : ∀ z, stalkObj E.val z →+ stalkObj E'.val z)
    (hsmul : ∀ z r t, G z (stalkCoeff Z z r • t) = stalkCoeff Z z r • G z t)
    (hG : ∀ z (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V)
      (hz : z ∈ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V),
      G z (moduleGerm E.val _ z hz (φ.app U V m n)) = moduleGerm E'.val _ z hz (ψ.app U V m n)) :
    ∃ g : E ⟶ E', ∀ (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U)
      (n : DSections N V),
      g.val.app (op (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V)) (φ.app U V m n) = ψ.app U V m n := by
  have hlin : ∀ z (P : OperatorStalk Z z) (t : stalkObj E.val z), G z (P • t) = P • G z t := by
    intro z P t
    obtain ⟨d, W, -, hzW, hW, ⟨c⟩⟩ := exists_coordinateChart (X := Z) (U := ⊤) (x := z) trivial
    let Φ := stalkFrame Z hW c hzW
    have ho : ∀ (i : Fin d) (t : stalkObj E.val z), G z (Φ.op i • t) = Φ.op i • G z t :=
        fun i t => by
      have ht : t ∈ Submodule.span (Z.left.presheaf.stalk z) _ := (hgen z).ge Submodule.mem_top
      induction ht using Submodule.span_induction with
      | zero => simp only [smul_zero, map_zero]
      | add t t' _ _ h h' => simp only [smul_add, map_add, h, h']
      | smul r t _ h =>
        change G z (Φ.op i • Φ.coeff r • t) = Φ.op i • G z (Φ.coeff r • t)
        rw [show G z (Φ.coeff r • t) = Φ.coeff r • G z t from hsmul z r t, smul_smul, smul_smul,
          Φ.op_coeff, add_smul, add_smul, mul_smul, mul_smul, map_add,
          show G z (Φ.coeff r • Φ.op i • t) = Φ.coeff r • G z (Φ.op i • t) from hsmul z r _, h]
        exact congrArg (_ + ·) (hsmul z (Φ.der i r) t)
      | mem t ht =>
        obtain ⟨_, hz, ⟨⟨U, m⟩, -, ⟨V, n⟩, -, rfl⟩, rfl⟩ := ht
        obtain ⟨A, hzA, hAU, hA, _, ⟨a⟩⟩ :=
          exists_coordinateSystem_le (Y := X) (V := U) (y := p.left z) hz.1
        obtain ⟨B, hzB, hBV, hB, _, ⟨b⟩⟩ :=
          exists_coordinateSystem_le (Y := Y) (V := V) (y := q.left z) hz.2
        let m' := restrictDSection M hAU m
        let n' := restrictDSection N hBV n
        have hzAB : z ∈ p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B := ⟨hzA, hzB⟩
        have hle : p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ≤ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V :=
          inf_le_inf (p.left.preimage_mono hAU) (q.left.preimage_mono hBV)
        have eφ : moduleGerm E.val _ z hz (φ.app U V m n) =
            moduleGerm E.val _ z hzAB (φ.app A B m' n') :=
          ((congrArg (moduleGerm E.val _ z hzAB) (φ.app_restrict hAU hBV m n)).trans
            (DerivedTensor.moduleGerm_res hle hzAB _)).symm
        refine (congrArg (fun t => G z (Φ.op i • t)) eφ).trans ?_
        refine Eq.trans ?_ (congrArg (Φ.op i • ·) ((congrArg (G z) eφ).trans
          (hG z A B m' n' hzAB))).symm
        exact map_stalkOp_pairing φ ψ (G z) (hsmul z) (hG z) hW c hzW i hA a hB b m' n' hzAB
    have hmon : ∀ (α : Fin d →₀ ℕ) (t : stalkObj E.val z),
        G z (Φ.opMonomial α • t) = Φ.opMonomial α • G z t := fun α => by
      induction hd : α.degree generalizing α with
      | zero =>
        intro t
        rw [(Finsupp.degree_eq_zero_iff α).1 hd, Φ.opMonomial_zero, one_smul, one_smul]
      | succ e ih =>
        intro t
        obtain ⟨α, i, rfl⟩ := DifferentialFrame.exists_eq_add_single (α := α)
          (by rintro rfl; simp at hd)
        rw [map_add, Finsupp.degree_single] at hd
        rw [add_comm α, Φ.opMonomial_add, Φ.opMonomial_single, mul_smul, mul_smul,
          ← ih α (by omega)]
        exact ho i _
    induction P using Φ.operator_induction generalizing t with
    | add P Q hP hQ => rw [add_smul, add_smul, map_add, hP, hQ]
    | mono r α => rw [mul_smul, mul_smul, ← hmon]; exact hsmul z r _
  have hloc : ∀ z (t : stalkObj E.val z), ∃ (W : Z.left.Opens) (hz : z ∈ W) (a : DSections E W)
      (b : DSections E' W), moduleGerm E.val W z hz a = t ∧
        ∀ y (hy : y ∈ W), moduleGerm E'.val W y hy b = G y (moduleGerm E.val W y hy a) :=
        fun z t => by
    have ht : t ∈ Submodule.span (Z.left.presheaf.stalk z) _ := (hgen z).ge Submodule.mem_top
    induction ht using Submodule.span_induction with
    | zero => exact ⟨⊤, trivial, 0, 0, map_zero _, fun y _ => by rw [map_zero, map_zero, map_zero]⟩
    | add t t' _ _ h h' =>
      obtain ⟨W₁, h₁, a, b, ha, hb⟩ := h
      obtain ⟨W₂, h₂, a', b', ha', hb'⟩ := h'
      refine ⟨W₁ ⊓ W₂, ⟨h₁, h₂⟩,
        restrictDSection E inf_le_left a + restrictDSection E inf_le_right a',
        restrictDSection E' inf_le_left b + restrictDSection E' inf_le_right b', ?_, fun y hy => ?_⟩
      · rw [map_add]
        exact congrArg₂ (· + ·) ((DerivedTensor.moduleGerm_res inf_le_left _ a).trans ha)
          ((DerivedTensor.moduleGerm_res inf_le_right _ a').trans ha')
      · rw [map_add, map_add, map_add]
        exact congrArg₂ (· + ·) (((DerivedTensor.moduleGerm_res inf_le_left hy b).trans
            (hb y hy.1)).trans
              (congrArg (G y) (DerivedTensor.moduleGerm_res inf_le_left hy a).symm))
          (((DerivedTensor.moduleGerm_res inf_le_right hy b').trans (hb' y hy.2)).trans
            (congrArg (G y) (DerivedTensor.moduleGerm_res inf_le_right hy a').symm))
    | smul r t _ h =>
      obtain ⟨W₁, h₁, a, b, ha, hb⟩ := h
      obtain ⟨W₂, h₂, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq Z.left.presheaf r
      have i₁ : W₁ ⊓ W₂ ≤ W₁ := inf_le_left
      let f' := restrictSections Z (inf_le_right : W₁ ⊓ W₂ ≤ W₂) f
      refine ⟨W₁ ⊓ W₂, ⟨h₁, h₂⟩, functionSMul E f' (restrictDSection E i₁ a),
        functionSMul E' f' (restrictDSection E' i₁ b), ?_, fun y hy => ?_⟩
      · refine (moduleGerm_functionSMul E _ _ _).trans ?_
        exact congrArg₂ (fun (r : Z.left.presheaf.stalk z) s => stalkCoeff Z z r • s)
          (TopCat.Presheaf.germ_res_apply Z.left.presheaf _ z _ f)
          ((DerivedTensor.moduleGerm_res i₁ _ a).trans ha)
      · rw [moduleGerm_functionSMul E' hy, moduleGerm_functionSMul E hy, hsmul]
        exact congrArg (_ • ·) (((DerivedTensor.moduleGerm_res i₁ hy b).trans (hb y hy.1)).trans
          (congrArg (G y) (DerivedTensor.moduleGerm_res i₁ hy a).symm))
    | mem t ht =>
      obtain ⟨_, hz, ⟨⟨U, m⟩, -, ⟨V, n⟩, -, rfl⟩, rfl⟩ := ht
      exact ⟨_, hz, φ.app U V m n, ψ.app U V m n, rfl, fun y hy => (hG y U V m n hy).symm⟩
  obtain ⟨g, hg⟩ := SheafOfModules.exists_hom_of_stalkMaps G hlin hloc
  exact ⟨g, fun U V m n => SheafOfModules.eq_of_moduleGerm_eq fun z hz =>
    (hg _ z hz _).trans (hG z U V m n hz)⟩

section Value

variable (ψ : DModulePairing p q M N E') (z : Z.left)

/-- The values of a pairing at a germ of the first argument, extended over the functions near
the point in the second. -/
def extendPairingRight (r : Z.left.presheaf.stalk z)
    (a : ↑(TopCat.Presheaf.stalk M.val.presheaf (p.left z))) :
    letI := (q.left.stalkMap z).hom.toAlgebra
    (Z.left.presheaf.stalk z ⊗[Y.left.presheaf.stalk (q.left z)]
      ↑(TopCat.Presheaf.stalk N.val.presheaf (q.left z))) →+
        ↑(TopCat.Presheaf.stalk E'.val.presheaf z) :=
  letI := (q.left.stalkMap z).hom.toAlgebra
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun s : Z.left.presheaf.stalk z => AddMonoidHom.mk'
        (fun b => (r * s) • germPairing ψ z a b)
        fun b b' => by rw [germPairing_add_right, smul_add])
      fun s s' => AddMonoidHom.ext fun b => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, mul_add, add_smul])
    fun c s b => by
      simp only [AddMonoidHom.mk'_apply]
      rw [germPairing_smul_right, smul_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
      exact congrArg (· • _) (by ring)

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] in
theorem extendPairingRight_tmul (r s : Z.left.presheaf.stalk z)
    (a : ↑(TopCat.Presheaf.stalk M.val.presheaf (p.left z)))
    (b : ↑(TopCat.Presheaf.stalk N.val.presheaf (q.left z))) :
    letI := (q.left.stalkMap z).hom.toAlgebra
    extendPairingRight ψ z r a (s ⊗ₜ b) = (r * s) • germPairing ψ z a b :=
  rfl

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] in
theorem extendPairingRight_add_scalar (r r' : Z.left.presheaf.stalk z)
    (a : ↑(TopCat.Presheaf.stalk M.val.presheaf (p.left z))) :
    extendPairingRight ψ z (r + r') a =
      extendPairingRight ψ z r a + extendPairingRight ψ z r' a := by
  let := (q.left.stalkMap z).hom.toAlgebra
  refine AddMonoidHom.ext fun w => ?_
  rw [AddMonoidHom.add_apply]
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, add_zero]
  | add w w' hw hw' => rw [map_add, map_add, map_add, hw, hw', add_add_add_comm]
  | tmul s b =>
    rw [extendPairingRight_tmul, extendPairingRight_tmul, extendPairingRight_tmul, add_mul,
      add_smul]

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] in
theorem extendPairingRight_add_left (r : Z.left.presheaf.stalk z)
    (a a' : ↑(TopCat.Presheaf.stalk M.val.presheaf (p.left z))) :
    extendPairingRight ψ z r (a + a') =
      extendPairingRight ψ z r a + extendPairingRight ψ z r a' := by
  let := (q.left.stalkMap z).hom.toAlgebra
  refine AddMonoidHom.ext fun w => ?_
  rw [AddMonoidHom.add_apply]
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, add_zero]
  | add w w' hw hw' => rw [map_add, map_add, map_add, hw, hw', add_add_add_comm]
  | tmul s b =>
    rw [extendPairingRight_tmul, extendPairingRight_tmul, extendPairingRight_tmul,
      germPairing_add_left, smul_add]

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] in
theorem extendPairingRight_balanced (c : X.left.presheaf.stalk (p.left z))
    (r : Z.left.presheaf.stalk z) (a : ↑(TopCat.Presheaf.stalk M.val.presheaf (p.left z))) :
    extendPairingRight ψ z (p.left.stalkMap z c * r) a = extendPairingRight ψ z r (c • a) := by
  let := (q.left.stalkMap z).hom.toAlgebra
  refine AddMonoidHom.ext fun w => ?_
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add w w' hw hw' => rw [map_add, map_add, hw, hw']
  | tmul s b =>
    rw [extendPairingRight_tmul, extendPairingRight_tmul, germPairing_smul_left, smul_smul]
    exact congrArg (· • _) (by ring)

/-- The values of a pairing on germs, extended over the functions near the point in each
argument. -/
def baseChangePairing :
    letI := (p.left.stalkMap z).hom.toAlgebra
    letI := (q.left.stalkMap z).hom.toAlgebra
    (Z.left.presheaf.stalk z ⊗[X.left.presheaf.stalk (p.left z)]
        ↑(TopCat.Presheaf.stalk M.val.presheaf (p.left z))) →+
      (Z.left.presheaf.stalk z ⊗[Y.left.presheaf.stalk (q.left z)]
          ↑(TopCat.Presheaf.stalk N.val.presheaf (q.left z))) →+
        ↑(TopCat.Presheaf.stalk E'.val.presheaf z) :=
  letI := (p.left.stalkMap z).hom.toAlgebra
  letI := (q.left.stalkMap z).hom.toAlgebra
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun r : Z.left.presheaf.stalk z =>
        AddMonoidHom.mk' (extendPairingRight ψ z r) (extendPairingRight_add_left ψ z r))
      fun r r' => AddMonoidHom.ext (extendPairingRight_add_scalar ψ z r r'))
    fun c r a => extendPairingRight_balanced ψ z c r a

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] in
theorem baseChangePairing_tmul (r s : Z.left.presheaf.stalk z)
    (a : ↑(TopCat.Presheaf.stalk M.val.presheaf (p.left z)))
    (b : ↑(TopCat.Presheaf.stalk N.val.presheaf (q.left z))) :
    letI := (p.left.stalkMap z).hom.toAlgebra
    letI := (q.left.stalkMap z).hom.toAlgebra
    baseChangePairing ψ z (r ⊗ₜ a) (s ⊗ₜ b) = (r * s) • germPairing ψ z a b :=
  rfl

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] in
theorem baseChangePairing_smul (c : Z.left.presheaf.stalk z) :
    letI := (p.left.stalkMap z).hom.toAlgebra
    letI := (q.left.stalkMap z).hom.toAlgebra
    ∀ (v : Z.left.presheaf.stalk z ⊗[X.left.presheaf.stalk (p.left z)]
        ↑(TopCat.Presheaf.stalk M.val.presheaf (p.left z)))
      (w : Z.left.presheaf.stalk z ⊗[Y.left.presheaf.stalk (q.left z)]
        ↑(TopCat.Presheaf.stalk N.val.presheaf (q.left z))),
      baseChangePairing ψ z (c • v) w = c • baseChangePairing ψ z v w ∧
        baseChangePairing ψ z v (c • w) = c • baseChangePairing ψ z v w := fun v w => by
  let := (p.left.stalkMap z).hom.toAlgebra
  let := (q.left.stalkMap z).hom.toAlgebra
  induction v using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero, AddMonoidHom.zero_apply, and_self]
  | add v v' hv hv' =>
    simp only [smul_add, map_add, AddMonoidHom.add_apply, hv.1, hv'.1, hv.2, hv'.2, and_self]
  | tmul r a =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero, and_self]
    | add w w' hw hw' => simp only [smul_add, map_add, hw.1, hw'.1, hw.2, hw'.2, and_self]
    | tmul s b =>
      simp only [TensorProduct.smul_tmul', baseChangePairing_tmul, smul_smul, smul_eq_mul]
      exact ⟨congrArg (· • _) (by ring), congrArg (· • _) (by ring)⟩

private theorem symm_ofBijective_apply {A B F : Type*} [Add A] [Add B] [FunLike F A B]
    [AddHomClass F A B] (f : F) (hf : Function.Bijective f) (a : A) :
    (AddEquiv.ofBijective f hf).symm (f a) = a :=
  (AddEquiv.ofBijective f hf).symm_apply_apply a

/-- The map that a pairing gives on the stalks of the tensor product of the inverse images. -/
def pairingStalkMap :
    stalkObj (tensorOverFunctions (transferPullback p M) (transferPullback q N)).val z →+
      stalkObj E'.val z :=
  letI := (p.left.stalkMap z).hom.toAlgebra
  letI := (q.left.stalkMap z).hom.toAlgebra
  (TensorProduct.liftAddHom
    (((baseChangePairing ψ z).compl₂
        (AddEquiv.ofBijective _
          (bijective_stalkBaseChange_transferUnit q N z)).symm.toAddMonoidHom).comp
      (AddEquiv.ofBijective _
        (bijective_stalkBaseChange_transferUnit p M z)).symm.toAddMonoidHom)
    fun c a b => by
      obtain ⟨v, rfl⟩ := (bijective_stalkBaseChange_transferUnit p M z).2 a
      obtain ⟨w, rfl⟩ := (bijective_stalkBaseChange_transferUnit q N z).2 b
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.compl₂_apply, AddEquiv.coe_toAddMonoidHom]
      rw [show (c • (transferUnit p M).stalkBaseChange z v) =
          (transferUnit p M).stalkBaseChange z (c • v) from (stalkBaseChange_smul p _ z c v).symm,
        show (c • (transferUnit q N).stalkBaseChange z w) =
          (transferUnit q N).stalkBaseChange z (c • w) from (stalkBaseChange_smul q _ z c w).symm]
      simp only [symm_ofBijective_apply]
      exact (baseChangePairing_smul ψ z c v w).1.trans
        (baseChangePairing_smul ψ z c v w).2.symm).comp
    (AddEquiv.ofBijective _
      (bijective_tensorStalkMap (transferPullback p M) (transferPullback q N)
        z)).symm.toAddMonoidHom

theorem pairingStalkMap_tensorStalkMap :
    letI := (p.left.stalkMap z).hom.toAlgebra
    letI := (q.left.stalkMap z).hom.toAlgebra
    ∀ v w, pairingStalkMap ψ z (tensorStalkMap _ _ z
        ((transferUnit p M).stalkBaseChange z v ⊗ₜ (transferUnit q N).stalkBaseChange z w)) =
      baseChangePairing ψ z v w := fun v w => by
  simp only [pairingStalkMap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    symm_ofBijective_apply, TensorProduct.liftAddHom_tmul,
    AddMonoidHom.compl₂_apply]

theorem pairingStalkMap_smul (c : Z.left.presheaf.stalk z)
    (t : stalkObj (tensorOverFunctions (transferPullback p M) (transferPullback q N)).val z) :
    pairingStalkMap ψ z (stalkCoeff Z z c • t) = stalkCoeff Z z c • pairingStalkMap ψ z t := by
  let := (p.left.stalkMap z).hom.toAlgebra
  let := (q.left.stalkMap z).hom.toAlgebra
  obtain ⟨t, rfl⟩ := (bijective_tensorStalkMap _ _ z).2 t
  rw [← tensorStalkMap_smul]
  induction t using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add t t' ht ht' => simp only [smul_add, map_add, ht, ht']
  | tmul a b =>
    obtain ⟨v, rfl⟩ := (bijective_stalkBaseChange_transferUnit p M z).2 a
    obtain ⟨w, rfl⟩ := (bijective_stalkBaseChange_transferUnit q N z).2 b
    rw [TensorProduct.smul_tmul', show (c • (transferUnit p M).stalkBaseChange z v) =
        (transferUnit p M).stalkBaseChange z (c • v) from (stalkBaseChange_smul p _ z c v).symm,
      pairingStalkMap_tensorStalkMap, pairingStalkMap_tensorStalkMap]
    exact (baseChangePairing_smul ψ z c v w).1

/-- The map of stalks takes the germ of `m ⊠ n` to that of the value of the pairing. -/
theorem pairingStalkMap_germ (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U)
    (n : DSections N V) (hz : z ∈ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V) :
    pairingStalkMap ψ z (moduleGerm (tensorOverFunctions _ _).val _ z hz
        ((pairingOfMaps (transferUnit p M) (transferUnit q N)).app U V m n)) =
      moduleGerm E'.val _ z hz (ψ.app U V m n) := by
  let := (p.left.stalkMap z).hom.toAlgebra
  let := (q.left.stalkMap z).hom.toAlgebra
  have e : ∀ {T : Over (Spec (CommRingCat.of k))} {f : Z ⟶ T}
      {P : SheafOfModules.{u} (differentialOperatorSheaf T)} {P' : SheafOfModules.{u}
        (differentialOperatorSheaf Z)} (χ : DModuleMap f P P') (y),
      χ.stalkHom z y = (letI := (f.left.stalkMap z).hom.toAlgebra
        χ.stalkBaseChange z (1 ⊗ₜ y)) := fun χ y => by
    rw [DModuleMap.stalkBaseChange_tmul, map_one, one_smul]
  refine (congrArg (pairingStalkMap ψ z)
    ((tensorStalkMap_germ (transferPullback p M) (transferPullback q N) hz _ _).symm.trans
      (congrArg₂ (fun a b => tensorStalkMap _ _ z (a ⊗ₜ b))
        ((moduleGerm_restrict_app p (transferUnit p M) inf_le_left hz m).trans (e _ _))
        ((moduleGerm_restrict_app q (transferUnit q N) inf_le_right hz n).trans (e _ _))))).trans ?_
  rw [pairingStalkMap_tensorStalkMap, baseChangePairing_tmul, mul_one, one_smul]
  exact germPairing_germ ψ hz.1 hz.2 m n

end Value

/-- A pairing with values in the tensor product of the inverse images, given by
`(m, n) ↦ (1 ⊗ m) ⊗ (1 ⊗ n)`, is universal if its values generate. -/
theorem isExternalProduct_of_isGeneratedBy {φ : DModulePairing p q M N E}
    (hE : E = tensorOverFunctions (transferPullback p M) (transferPullback q N))
    (hφ : φ ≍ pairingOfMaps (transferUnit p M) (transferUnit q N))
    (hgen : IsGeneratedBy E (pairingSections φ Set.univ Set.univ)) : φ.IsExternalProduct := by
  subst hE
  cases hφ
  intro E' ψ
  obtain ⟨g, hg⟩ := exists_hom_of_pairings _ ψ hgen (pairingStalkMap ψ)
    (pairingStalkMap_smul ψ) (pairingStalkMap_germ ψ)
  refine ⟨g, hg, fun g' hg' => hgen.hom_ext ?_⟩
  rintro _ ⟨⟨U, m⟩, -, ⟨V, n⟩, -, rfl⟩
  exact (hg' U V m n).trans (hg U V m n).symm

/-- **The sections `m ⊠ n` are the universal pairing.** -/
theorem isExternalProduct_externalPairing (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [Smooth Y.hom] [Smooth (X ⨯ Y).hom] (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    (externalPairing X Y M N).IsExternalProduct :=
  isExternalProduct_of_isGeneratedBy (externalProduct_obj_obj_eq M N) (externalPairing_heq M N)
    (isGeneratedBy_externalPairing X Y M N)

end LanglandsSatake
