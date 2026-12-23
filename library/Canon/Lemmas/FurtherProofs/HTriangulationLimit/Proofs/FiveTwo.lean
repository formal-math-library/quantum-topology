import Canon.Lemmas.FurtherTheory.KnotTriangulations.Proofs.FiveTwo
import Canon.Lemmas.FurtherTheory.KnotTriangulations.Mirror
import Canon.Lemmas.FurtherProofs.HTriangulationLimit.FiveTwo
import Canon.Lemmas.FurtherProofs.HTriangulationLimit.GluedPairs

/-!
# The pinched triangulation with the knot `5₂` is an H-triangulation

A chain of starrings joins the pinched triangulation to the small H-triangulation of the knot.

## Main results

* `FurtherProofs.HTriangulationLimit.isOneVertexHTriangulation_fiveTwo`
-/

open FurtherTheory FurtherTheory.TriangulationSigns QuantisationTheory.FiveTwo QuantumTeichmuller
open scoped Manifold

namespace FurtherProofs.HTriangulationLimit

/-- The first link of the chain. -/
def fiveTwoLink : MarkedGluing.Link :=
  { isFine := true
    last := 7
    code :=
      [0x4800022704c901e101e1, 0x4800026c05c900e100e1, 0x3e406c9016c0027, 0x2e406b407d80793,
       0x66c05d807e100d2, 0x6b407d804d801d2, 0x3b405b4046c02d2, 0x33903d805d804e1]
    star := 0x1e1b
    pieces :=
      [228, 484, 996, 1252, 2532, 2788, 3044, 3300] }

/-- The other links of the chain. -/
def fiveTwoLinks : List MarkedGluing.Link := [
  { isFine := false
    last := 4
    code :=
      [0x44e04c901d80193, 0x3900d803e102e4, 0x100804b403e403e401e4, 0x100804e402e402e401e1,
       0x3e402b4004e00d2]
    star := 0x33311
    pieces :=
      [2505, 3526, 4430, 228, 2273, 3273, 4153, 1252] },
  { isFine := true
    last := 8
    code :=
      [0x22706c901e10393, 0x26c07c903d800e1, 0x64e08c9016c0027, 0x3901d805e104e4,
       0x100807b405e405e403e4, 0x100808e404e404e403e1, 0x86c07d8024e00d2, 0x8b404b406d801d2,
       0x5e407b4066c02d2]
    star := 0xe111b
    pieces :=
      [228, 484, 996, 1252, 2276, 3300, 4580, 4836, 5092] },
  { isFine := false
    last := 5
    code :=
      [0x37204d202e101e4, 0x1008043902e402e400e4, 0x1008053901e401e400e1, 0x5b404e4008d05e1,
       0x5e403e400c90193, 0x4e403b403e10293]
    star := 0x333111
    pieces :=
      [3529, 4550, 5454, 228, 1252, 2276, 3297, 4297, 5177] },
  { isFine := true
    last := 9
    code :=
      [0x37206d202e101e4, 0x1008063902e402e400e4, 0x1008073901e401e400e1, 0x56c04d8008d07e1,
       0x5b406e403d808e1, 0x8b404b4036c09e1, 0x9e404e400c90193, 0x92708c603e10293,
       0x9b405b404e107c6, 0x6e408b405e10727]
    star := 0xd1e111
    pieces :=
      [228, 1252, 2276, 3556, 3812, 4068, 4324, 5348, 5860, 6116] },
  { isFine := false
    last := 6
    code :=
      [0x47203d202e101e4, 0x1008033902e402e400e4, 0x1008043901e401e400e1, 0x63605d800c90193,
       0x6b405e4008d0293, 0x6e404e403d806c9, 0x5e404b405d20387]
    star := 0x3331111
    pieces :=
      [228, 1252, 2276, 4580, 5592, 6520, 3300, 4324, 5318, 6198] },
  { isFine := true
    last := 9
    code :=
      [0x67201c603e102e4, 0x77205d204e100c6, 0x1008053904e403e400e4, 0x1008063904d802e400e1,
       0x1008073902e403d801e1, 0x93608d801c90293, 0x7b408e4008d0393, 0x9b406b4018d0493,
       0x9e406e405d809c9, 0x8e407b408d20587]
    star := 0x11c1615
    pieces :=
      [228, 740, 1252, 2532, 2788, 3300, 4836, 5092, 5348, 6372] },
  { isFine := false
    last := 5
    code :=
      [0x1008013905e104c904c9, 0x33602d805c60093, 0x3e4043601d803c9, 0x2e4053602d20187,
       0x2080028700d200d205e4, 0x2080038700e101c604e4]
    star := 0xee1111
    pieces :=
      [4553, 5592, 228, 4809, 5857, 1252, 4918, 6086, 2276, 3300] },
  { isFine := true
    last := 9
    code :=
      [0x1008013909e108c908c9, 0x53602d809c60093, 0x46c03d801d806c9, 0x4b4083602d805c9,
       0x7e403b4026c07c9, 0x72706c603d20187, 0x7b4093602d205c6, 0x4e406b404d20527,
       0x2080038700d200d209e4, 0x2080068700e101c608e4]
    star := 0x11de11
    pieces :=
      [228, 1252, 2532, 2788, 3044, 3300, 3812, 4068, 4324, 5348] },
  { isFine := false
    last := 6
    code :=
      [0x1008013903e102c902c9, 0x53604d803c60093, 0x2080054b00d200d203e4, 0x2080042700e101c602e4,
       0x6b405e401d80327, 0x6e404e4021e0187, 0x5e404b406930639]
    star := 0x3331111
    pieces :=
      [228, 1252, 4580, 5592, 6520, 5348, 4294, 6183, 2276, 3300] },
  { isFine := true
    last := 10
    code :=
      [0x1008013905e104c904c9, 0x83603c602e10093, 0x73603d805c601e1, 0x93606d802d801c6,
       0x2080074b00d200d205e4, 0x2080062700e102c604e4, 0xab408e403d80527, 0x96c08d8041e0287,
       0x9b406e407d80187, 0xae408b4076c0387, 0x9e406b40a930a39]
    star := 0x1e11171
    pieces :=
      [228, 1252, 1508, 1764, 2276, 3300, 4324, 5604, 5860, 6116, 6372] },
  { isFine := false
    last := 7
    code :=
      [0x1008054e02e101c901c9, 0x2080061b00d200d202e4, 0x2080032700e1062701e4, 0x4b405c907360227,
       0x72d03b404930439, 0x7b406e4004e03d2, 0x7e405e40227011b, 0x6e405b403870463]
    star := 0x33311111
    pieces :=
      [228, 5433, 6454, 7454, 1252, 2276, 3300, 6369, 5321, 7213, 4324] },
  { isFine := true
    last := 11
    code :=
      [0x1008074e04e103c902c9, 0x20800a1b03c602e104e4, 0x91b03d800d201e1, 0x2080081b00d202d801c6,
       0x2080052700e1082701e4, 0x6b407c90b360427, 0xb2d05b406930639, 0xbb409e4004e05d2,
       0xa6c09d80427031b, 0xab407e408d8021b, 0xbe409b4086c011b, 0xae407b405870663]
    star := 0x1e111171
    pieces :=
      [228, 1252, 1508, 1764, 2276, 3300, 4324, 5348, 6628, 6884, 7140, 7396] },
  { isFine := false
    last := 8
    code :=
      [0x1008044e01e10827072d, 0x2080022700e108720639, 0x3b404c905360127, 0x52d02b403930339,
       0x5b4078d004e02d2, 0x62d04b402870363, 0x10408b407e401930563, 0x8e406e400630472,
       0x100807e406b40027018d]
    star := 0x333111111
    pieces :=
      [228, 6457, 7478, 8478, 1252, 2276, 3300, 4324, 8369, 7309, 6189, 5348] },
  { isFine := true
    last := 11
    code :=
      [0x100801b402e10b27092d, 0x54e00b40a27082d, 0x2080032700e10a720739, 0x4b405c906360227,
       0x62d03b404930439, 0x6b4088d014e03d2, 0x72d05b403870463, 0x1040bb409e402930663,
       0xae409c601630572, 0xbe407e4006308c6, 0x8e40bc60127028d, 0x100809e407b400270ac6]
    star := 0x55111111c
    pieces :=
      [740, 996, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 7908, 8420, 8932] },
  { isFine := false
    last := 7
    code :=
      [0x20800127061b076c0539, 0x2b403c904360027, 0x42d01b402930239, 0x4b4072d07e401d2,
       0x52d03b401870263, 0x10406e406e400930463, 0x10405e405e4001b07e4, 0x6c036303e406e4]
    star := 0xee111111
    pieces :=
      [6430, 7502, 228, 1252, 2276, 3300, 4324, 5348, 7878, 6884, 8071, 7092] },
  { isFine := true
    last := 11
    code :=
      [0x20800127081b0b6c0739, 0x2b403c906360027, 0x62d01b402930239, 0x5270a2d04e101d2,
       0x56c0b2d0ae403e1, 0x6b4092d046c0327, 0x72d05b401870263, 0x10408e408e400930663,
       0x10407e407e4001b09e4, 0xb2705630ae108e4, 0xb6c036304e409e1, 0x6c04630a6c0927]
    star := 0xb111b111
    pieces :=
      [228, 1252, 2276, 3300, 3556, 4068, 4324, 5348, 6372, 7396, 7652, 8164] },
  { isFine := false
    last := 8
    code :=
      [0x20800127051b07930439, 0x2b406d203360027, 0x32d01b402930239, 0x42d081e01870263,
       0x10405e405e400930363, 0x10404e404e4001b08d8, 0x8b407e401c907b1, 0x8e406e406b10039,
       0x7e406b4034b05d8]
    star := 0x333111111
    pieces :=
      [228, 1252, 2276, 6601, 7622, 8526, 3300, 4324, 5348, 8408, 6291, 7195] },
  { isFine := true
    last := 12
    code :=
      [0x20800127051b09930439, 0x2b406d203360027, 0x32d01b402930239, 0x42d0c1e01870263,
       0x10405e405e400930363, 0x10404e404e4001b0cd8, 0x86c07d801c909b1, 0x8b40ae406d80bb1,
       0xcb407b4066c0ab1, 0xb270ac606b10039, 0xbb407e408b109c6, 0xce40ab407b10927,
       0xbe408b4034b05d8]
    star := 0x1de111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 6628, 6884, 7140, 7396, 7908, 8164, 8420] },
  { isFine := false
    last := 9
    code :=
      [0x20800127051b07d20439, 0x2b407d203360027, 0x32d01b402930239, 0x42d061e01870263,
       0x10405e405e400930363, 0x10404e404e4001b06d8, 0x83609d8034b05d8, 0x9b408e401c900c9,
       0x9e407e409d20687, 0x8e407b406d808c9]
    star := 0x3331111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 7652, 8664, 9592, 7348, 9414, 8246, 6372] },
  { isFine := true
    last := 13
    code :=
      [0x20800127071b09d20639, 0x3270ad202e10027, 0x36c09d2053601e1, 0x4b40bd2026c0127,
       0x52d03b404930439, 0x62d081e02870463, 0x10407e407e400930563, 0x10406e406e4001b08d8,
       0xc360dd8054b07d8, 0xb270ac602c900c9, 0xbb40ce401c909c6, 0xdb40ab403c90927,
       0xde40ae40dd20887, 0xce40bb408d80cc9]
    star := 0x11d11111b1
    pieces :=
      [228, 1252, 1508, 2020, 2276, 3300, 4324, 5348, 6372, 7396, 7908, 8164, 8420, 9444] },
  { isFine := false
    last := 10
    code :=
      [0x2080084b041b09d20339, 0x22d0a1e01930139, 0x32d051e09270163, 0x10404e404e400930263,
       0x10403e403e4001b05d8, 0x63607d8024b04d8, 0x7e408c607d20587, 0x6e40a8705d806c9,
       0xab409e4001e06c6, 0xae408e4022700c9, 0x9e408b4014b0736]
    star := 0x33311111111
    pieces :=
      [228, 8649, 9670, 10574, 1252, 2276, 3300, 4324, 5348, 9444, 8390, 10279, 6372, 7396] },
  { isFine := true
    last := 14
    code :=
      [0x20800c4b02c601e10539, 0xb4b02d80dd200e1, 0x20800a4b061b01d800c6, 0x42d0e1e03930339,
       0x52d071e0d270363, 0x10406e406e400930463, 0x10405e405e4021b07d8, 0x83609d8044b06d8,
       0x9e40ac609d20787, 0x8e40e8707d808c9, 0xc270bc6021e08c6, 0xcb40de4011e0ac6,
       0xeb40bb4001e0a27, 0xee40be4042701c9, 0xde40cb4034b0936]
    star := 0x11d11111117
    pieces :=
      [228, 484, 740, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 8420, 8932, 9188, 9444, 10468] },
  { isFine := false
    last := 11
    code :=
      [0x12d081e00930039, 0x22d041e07270063, 0x10403e403e409e40163, 0x10402e402e40bb404d8,
       0x53606d8014b03d8, 0x6e40b8706d20487, 0x5e4088704d805c9, 0x8e40a8701270a2d,
       0x7e40987004b0636, 0x1040bb40ae402e40836, 0xbe409e407630736, 0x10080ae409b403b40536]
    star := 0x333111111111
    pieces :=
      [9529, 10550, 11550, 228, 1252, 2276, 3300, 4324, 5348, 6372, 11444, 10375, 9255, 7396,
       8420] },
  { isFine := true
    last := 15
    code :=
      [0x12d0c1e00930039, 0x32702c60b270063, 0x3b4061e0a2701c6, 0x42d02b409270127,
       0x10405e405e40de40363, 0x10404e404e40fb406d8, 0x73608d8024b05d8, 0x8e40f8708d20687,
       0x7e40c8706d807c9, 0xb270ac603270e2d, 0xbb40e87022709c6, 0xce40ab401270927,
       0xbe40d87004b0836, 0x1040fb40ee404e40c36, 0xfe40de409630a36, 0x10080ee40db405b40736]
    star := 0x1111d11111d1
    pieces :=
      [228, 1252, 1764, 2020, 2276, 3300, 4324, 5348, 6372, 7396, 7908, 8164, 8420, 9444, 10468,
       11492] },
  { isFine := false
    last := 12
    code :=
      [0xa6c061e00930039, 0x10402e402e407e40c39, 0x10401e401e409b403d8, 0x43605d80b2702d8,
       0x5e4098705d20387, 0x4e4068703d804c9, 0xa270787004b0536, 0x10409b408e401e40636,
       0x9e407e40c720be4, 0x100808e407b402b40436, 0xcb40be4006c0627, 0xce40ae4032708e4,
       0xbe40ab40193088d]
    star := 0x3331111111111
    pieces :=
      [228, 10721, 11730, 12658, 1252, 2276, 3300, 4324, 5348, 12468, 11399, 10279, 6372, 7396,
       8420, 9444] },
  { isFine := true
    last := 16
    code :=
      [0xc6c061e00930039, 0x10402e402e407e40e39, 0x10401e401e40bb403d8, 0x43605d80d2702d8,
       0x5e40b8705d20387, 0x4e4068703d804c9, 0xc270787004b0536, 0x1040bb409e401e40636,
       0xa2709c60f720de4, 0xab407e4107208c6, 0xbe409b40e720827, 0x10080ae407b402b40436,
       0xfb40de4006c0627, 0x10e40ce4032708e4, 0x106c0fd801930a8d, 0x10b40cb40ed8088d,
       0xde40fb40e6c098d]
    star := 0xe111d11111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 8420, 8932, 9188, 9444, 10468, 11492,
       12772, 13028, 13284] },
  { isFine := false
    last := 13
    code :=
      [0x96c061e00930039, 0x10402e402e407e40d78, 0x10401e401e408b403d8, 0x43605d80a2702d8,
       0x5e4088705d20387, 0x4e4068703d804c9, 0x9270787004b0536, 0x10408b40cd201e40636,
       0x10080d7207b402b40436, 0xb2d0ae4006c0627, 0xc2d09e403270be1, 0xdb40ce40ae10963,
       0xde40be407c90a63, 0xce40bb4088d019c]
    star := 0x33311111111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 11745, 12754, 13682, 8420, 9444, 10468,
       13537, 11405, 12333] },
  { isFine := true
    last := 17
    code :=
      [0xb6c081e00930039, 0x104036c02d809e41078, 0x3b404e401d81178, 0x10404e402b4016c0f78,
       0x10403e402e40ab405d8, 0x63607d80c2704d8, 0x7e40a8707d20587, 0x6e4088705d806c9,
       0xb270987004b0736, 0x1040ab40ed201e40836, 0x10080f7209b404b40636, 0xd2d0ce4006c0827,
       0xe2d0be405270de1, 0x10b40ee40ce10b63, 0x11e40de409c90c63, 0x116c10d80a8d039c,
       0x11b40db40fd8019c, 0xee410b40f6c029c]
    star := 0xe11111111111e1
    pieces :=
      [228, 1508, 1764, 2020, 2276, 3300, 4324, 5348, 6372, 7396, 8420, 9444, 10468, 11492,
       12516, 13796, 14052, 14308] },
  { isFine := false
    last := 14
    code :=
      [0x86c051e00930039, 0x1040e780dd807b402d8, 0x33604d8092701d8, 0x4e4078704d20287,
       0x3e4058702d803c9, 0x8270687004b0436, 0x10407b40bd20ce40536, 0x10080e3606b401b40336,
       0xa2d09e4006c0527, 0xb2d08e402270ae1, 0xc2d0be409e10863, 0xd2d0ae406c90963,
       0x1040eb40de406e40a63, 0xee40ce401d80b63, 0x10080de40cb4019c0787]
    star := 0x333111111111111
    pieces :=
      [228, 12772, 13784, 14712, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 8420, 9444, 10468,
       11492, 14561, 12429, 13357] },
  { isFine := true
    last := 17
    code :=
      [0x96c061e00930039, 0x10780ed802e103d8, 0x10411780fd808b401e1, 0x43605d80a2701d8,
       0x5e4088705d20387, 0x4e4068703d804c9, 0x9270787004b0536, 0x10408b40cd20de40636,
       0x1008103607b402b40436, 0xb2d0ae4006c0627, 0xc2d09e403270be1, 0xd2d0ce40ae10963,
       0xe2d0be407c90a63, 0x10411b40fe407e40b63, 0x10e40fc601d80c63, 0x11e40de402d80ec6,
       0xee411c6019c0887, 0x10080fe40db4029c10c6]
    star := 0x551111111111131
    pieces :=
      [228, 1252, 1508, 2276, 3300, 4324, 5348, 6372, 7396, 8420, 9444, 10468, 11492, 12516,
       13540, 14052, 14564, 15076] },
  { isFine := false
    last := 13
    code :=
      [0x76c041e00930039, 0x23603d808270cc9, 0x3e4068703d20187, 0x2e4048701d802c9,
       0x7270587004b0336, 0x10406b40ad20be40436, 0x10080ce405b40db40236, 0x92d08e4006c0427,
       0xa2d07e4012709e1, 0xb2d0ae408e10763, 0xc8d09e405c90863, 0x1040de40de405e40963,
       0x6e40a7201d20de4, 0x1040be40be406b40ce4]
    star := 0xee111111111111
    pieces :=
      [228, 12769, 13796, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 8420, 9444, 10468, 11492,
       12998, 14052, 13191, 14260] },
  { isFine := true
    last := 17
    code :=
      [0x96c061e00930039, 0x32702c60c2710c9, 0x3b405d80b2701c6, 0x43602b40a270127,
       0x5e4088705d20387, 0x4e4068702d804c9, 0x9270787004b0536, 0x10408b40ed20fe40636,
       0x100810e407b411b40436, 0xd2d0be4006c0627, 0xc270bc603270de1, 0xcb409e402270ac6,
       0xe2d0bb401270a27, 0xf2d0ee40ae10963, 0x108d0de407c90c63, 0x10411e411e407e40d63,
       0x8e40e7201d211e4, 0x1040fe40fe408b410e4]
    star := 0x11111d111111d1
    pieces :=
      [228, 1252, 1764, 2020, 2276, 3300, 4324, 5348, 6372, 7396, 8420, 8932, 9188, 9444, 10468,
       11492, 12516, 13540] },
  { isFine := false
    last := 14
    code :=
      [0x66c031e00930039, 0x2e4058702d20ee1, 0x1e403870dc601c9, 0x6270487004b0236,
       0x10405b408d209e40336, 0x10080ae404b40bb40136, 0x72d0d87006c0327, 0x92d08e40eb10663,
       0xa8d07e404c90c6c, 0x1040be40be404e40763, 0x5e408720cc60be4, 0x10409e409e405b40ae4,
       0xeb40de40ac6086c, 0xee40ce402c60636, 0xde40cb401e107b1]
    star := 0x333111111111111
    pieces :=
      [228, 12769, 13778, 14706, 1252, 2276, 3300, 4324, 5348, 6372, 14516, 13447, 12327, 7396,
       8420, 9444, 10468, 11492] },
  { isFine := true
    last := 17
    code :=
      [0x66c031e00930039, 0x2e4058702d211e1, 0x1e4038710c601c9, 0x6270487004b0236,
       0x10405b408d20ae40336, 0x10080ce404b40db40136, 0x72d1087006c0327, 0xa2d09e411b10663,
       0xc8d09d804c90f6c, 0xb8d07e408d80e6c, 0x1040de40de404e40763, 0xc2709720ec60de4,
       0x5e408720fc60b27, 0x1040ae40ae405b40be4, 0xfb410e40bc6096c, 0x11b40eb40cc6086c,
       0x11e40ee402c60636, 0x10e40fb401e107b1]
    star := 0x11c191611111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 8676, 8932, 9444, 10468, 11236, 11492,
       13028, 13284, 13540, 14564] },
  { isFine := false
    last := 13
    code :=
      [0x66c031e00930039, 0x2e4058702d20be1, 0x1e403870ac601c9, 0x6270487004b0236,
       0x10405b40cd808e40336, 0x10080cd804b409b40136, 0x72d0a87006c0327, 0x82d0dd20bb10663,
       0x10409e409e404e40763, 0x10408e408e405b40d1b, 0xbe40d2d02c60636, 0xae40c2d01e107b1,
       0x5d80b6304d80de4, 0x91b0a6307c90ce4]
    star := 0xee111111111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 12742, 13778, 8420, 14107, 13272, 9444,
       13869, 12941, 10468, 11492] },
  { isFine := true
    last := 16
    code :=
      [0x86c031e00930039, 0x2e4068702d20de1, 0x1e403870cc601c9, 0x8270487004b0236,
       0x6b40ed805e10336, 0x10407b40fd80ae404e1, 0xed804b407e10136, 0x10080fd805b40bb406e1,
       0x92d0c87006c0327, 0xa2d10d20db10863, 0x1040be40be405e40963, 0x1040ae40ae407b4101b,
       0xde4102d02c60836, 0xce40f2d01e109b1, 0x6d80fc604d810e4, 0x7d80d6305d80ec6,
       0xb1b0c6309c90ee4]
    star := 0x15111111331111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 4580, 5348, 5604, 6372, 7396, 8420, 9444, 10468, 11492,
       12516, 13028, 13540] },
  { isFine := false
    last := 12
    code :=
      [0x46c031e00930039, 0x2e40b7202d209e1, 0x1e4038708c601c9, 0x4270b93004b0236,
       0x52d0887006c0327, 0x62d0ad209b10463, 0x10407e407e40ce40563, 0x10406e406e40c6c0a1b,
       0x9e40a2d02c60436, 0x8e40c2d01e105b1, 0x71b086305c90bc6, 0x18d0ac603390ce4,
       0x104076c096306e40be4]
    star := 0xee11111111111
    pieces :=
      [228, 1252, 2276, 3300, 11745, 12772, 12179, 13212, 4324, 5348, 6372, 7396, 8420, 9444,
       11974, 13028, 10468] },
  { isFine := true
    last := 16
    code :=
      [0x46c031e00930039, 0x2e40f7202d20be1, 0x1e403870ac601c9, 0x4270f93004b0236,
       0x52d0a87006c0327, 0x72706c60bb10463, 0x7b40ed20db105c6, 0x82d06b40cb10527,
       0x10409e409e410e40763, 0x10408e408e4106c0e1b, 0xde40e2d02c60436, 0xd6c0cd801e105b1,
       0xdb4102d0bd807b1, 0xae40cb40b6c06b1, 0x91b0a6306c90fc6, 0x18d0ec6033910e4,
       0x104096c0c6308e40fe4]
    star := 0x111e111d11111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 5860, 6116, 6372, 7396, 8420, 9700, 9956, 10212, 10468,
       11492, 12516] },
  { isFine := false
    last := 13
    code :=
      [0x46c031e00930039, 0x2e4097202d20bb4, 0x1e4038707c601c9, 0x4270993004b0236,
       0xb6c0787006c0327, 0x10406e406e40ae40d39, 0x10405e405e40a6c081b, 0xc39082d02c60436,
       0x61b07630ce409c6, 0x18d08c603390ae4, 0x104066c0d8705e409e4, 0xdb40ce4046c01b4,
       0xde40be408e40793, 0xce40bb405930a36]
    star := 0x33311111111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 11745, 12754, 13682, 5348, 6372, 7396, 11441, 13513, 12345,
       8420, 9444, 10468] },
  { isFine := true
    last := 17
    code :=
      [0x46c031e00930039, 0x2e4097202d20db4, 0x1e4038707c601c9, 0x4270993004b0236,
       0xd6c0787006c0327, 0x10406e406e40be40f39, 0x10405e405e40c6c081b, 0xe39082d02c60436,
       0x61b07630ee409c6, 0x18d08c603390ae4, 0xc2711870be109e4, 0x1040c6c0f8705e40ae1,
       0x104066c10870b6c0a27, 0x10b40ee4046c01b4, 0x11e40de408e40793, 0x116c10d805930b36,
       0x11b40db40fd80c36, 0xee410b40f6c0a36]
    star := 0xe11b1111111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 8420, 9444, 10468, 10724, 11236, 11492,
       12516, 13796, 14052, 14308] },
  { isFine := false
    last := 14
    code :=
      [0x46c031e00930039, 0x2e4097202d20ab4, 0x1e4038707c601c9, 0x4270993004b0236,
       0xa6c0787006c0327, 0x10406e406e40dc60d6c, 0x10405e405e40ec6081b, 0xb39082d02c60436,
       0x61b07630be409c6, 0x18d08c603390cc9, 0xe2d0be4046c01b4, 0xc390ae408e40793,
       0xeb40de409d20b93, 0x1040ee40ce405c6056c, 0x1040de40cb406c60a63]
    star := 0x333111111111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 8420, 9444, 12745, 13766, 14670, 10468,
       11492, 13489, 14477, 12345] },
  { isFine := true
    last := 18
    code :=
      [0x46c031e00930039, 0x2e40b7202d20cb4, 0x1e4038709c601c9, 0x4270b93004b0236,
       0xc6c0987006c0327, 0x104076c06d80fc6116c, 0x7b408e405d8106c, 0x10408e406b4056c0f6c,
       0x10407e406e412c60a1b, 0xd390a2d02c60436, 0x81b09630de40bc6, 0x18d0ac603390ec9,
       0x122d0de4046c01b4, 0xe390ce40ae40993, 0x12b410e40bd20d93, 0x104116c10d805c6076c,
       0x11b40ee40fd8066c, 0x10412e410b40f6c056c, 0x10411e40eb408c60c63]
    star := 0x1e1111111e11111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5604, 5860, 6116, 6372, 7396, 8420, 9444, 10468, 11492,
       12516, 13796, 14052, 14308, 14564] },
  { isFine := false
    last := 15
    code :=
      [0x46c031e00930039, 0x2e4087202d209b4, 0x1e4038706c601c9, 0x4270893004b0236,
       0x96c0687006c0327, 0x1040f780ed80cc6071b, 0xa39072d02c60436, 0x51b06630ae408c6,
       0x18d07c603390bc9, 0xc2d0ae4046c01b4, 0xb3909e407e40693, 0xcb40e8d08d20a93,
       0x1040d2d0bb405c60963, 0x3440fb40ee40f930c63, 0xfe40de405d80b72, 0x30880ee40db4059c0d39]
    star := 0x3331111111111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 13796, 14808, 15736, 5348, 6372, 7396, 8420, 9444, 10468,
       11492, 15537, 14477, 13357, 12516] },
  { isFine := true
    last := 18
    code :=
      [0x46c031e00930039, 0x2e4097202d20ab4, 0x1e4038707c601c9, 0x4270993004b0236,
       0xa6c0787006c0327, 0x11780fd806e1081b, 0x104127810d80dc605e1, 0xb39082d02c60436,
       0x51b07630be409c6, 0x18d08c603390cc9, 0xd2d0be4046c01b4, 0xc390ae408e40793,
       0xdb40f8d09d20b93, 0x1040e2d0cb406c60a63, 0x34412b410e411930d63, 0x11e410c605d80c72,
       0x12e40ee406d80fc6, 0x20800fe412c6059c0e39, 0x308810e40eb4069c11c6]
    star := 0x5511111111311111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 5604, 6372, 7396, 8420, 9444, 10468, 11492, 12516,
       13540, 14564, 15076, 15588, 16100] },
  { isFine := false
    last := 14
    code :=
      [0x25201e402b401e403d2, 0x25200e403b400e402d2, 0x1200b401c904e105d2, 0x1201b400c906e405e1,
       0x73908c909d802e1, 0x7e402c903e109e4, 0xe390ac903e409e1, 0x5e40be40ed80493,
       0x9e40ad80d9c04d2, 0x8e404d806e105e4, 0xb390ce408d806d2, 0xc7807e40de40a93,
       0xc390ae40b9c0c93, 0x8780ed80be40e93, 0xd3907d80dd80693]
    star := 0x111111111111be1
    pieces :=
      [12435, 14444, 13468, 11309, 10267, 2505, 1752, 8390, 4135, 7243, 6219, 9243, 5228, 3213,
       216, 2276, 1496, 2855, 1912] }]

/-- The first link is joined to the table of the small H-triangulation. -/
theorem joins_fiveTwoLink :
    fiveTwoLink.Joins (fiveTwoRest.getLastD fiveTwoFirst).gluing := by
  decide +kernel

/-- Consecutive links are joined. -/
theorem isChain_fiveTwoLinks :
    (fiveTwoLink :: fiveTwoLinks).IsChain fun l l' => l'.Joins l.gluing := by
  decide +kernel

/-- The triangulation has one vertex. -/
theorem eqvGen_cornerStep_fiveTwo (x y : fiveTwo.Tet × Fin 4) :
    Relation.EqvGen (CornerStep fiveTwo) x y :=
  eqvGen_of_rank (α := Fin 15 × Fin 4) (0, 0)
    (fun x => (![![(0, 0), (3, 0), (3, 1), (1, 3)], ![(0, 0), (2, 0), (2, 1), (3, 2)],
        ![(0, 0), (0, 1), (0, 3), (1, 3)], ![(1, 0), (1, 1), (5, 2), (0, 3)],
        ![(9, 0), (2, 0), (7, 3), (8, 3)], ![(3, 1), (7, 1), (7, 2), (2, 3)],
        ![(3, 0), (14, 2), (9, 2), (10, 3)], ![(5, 0), (11, 1), (4, 1), (14, 3)],
        ![(13, 0), (10, 2), (4, 1), (13, 2)], ![(6, 1), (8, 1), (8, 2), (4, 3)],
        ![(12, 0), (6, 0), (6, 1), (12, 3)], ![(7, 0), (12, 2), (10, 1), (13, 3)],
        ![(12, 1), (10, 1), (12, 1), (11, 2)], ![(14, 0), (8, 2), (14, 1), (14, 2)],
        ![(13, 1), (6, 0), (13, 1), (6, 2)]] :
        Fin 15 → Fin 4 → Fin 15 × Fin 4) x.1 x.2)
    (fun x => (![![0, 3, 4, 7], ![1, 2, 5, 6], ![1, 4, 8, 7], ![2, 3, 5, 8], ![8, 2, 8, 7],
        ![4, 9, 4, 8], ![3, 6, 5, 8], ![5, 8, 3, 7], ![7, 8, 3, 6], ![7, 9, 4, 8], ![7, 4, 7, 7],
        ![6, 7, 5, 7], ![6, 5, 6, 6], ![6, 4, 5, 6], ![5, 4, 5, 6]] :
        Fin 15 → Fin 4 → ℕ) x.1 x.2)
    (by unfold CornerStep fiveTwo; decide +kernel) x y

/-- Any two tetrahedra are linked by glued sides. -/
theorem isLinked_fiveTwo : IsLinked fiveTwo :=
  isLinked_of_rank (0 : Fin 15) (![0, 1, 3, 2, 0, 1, 1, 3, 0, 0, 0, 2, 2, 2, 0] : Fin 15 → Fin 4)
    (![0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 3] : Fin 15 → ℕ) (by
      show ∀ t : Fin 15, _
      unfold fiveTwo
      decide +kernel)

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The triangulation is glued to the pair** of the sphere and the knot. -/
theorem isGluedPair_fiveTwo (hK : Knot.IsFiveTwo K) :
    IsGluedPair fiveTwo K.carrier (fiveTwo.edge (0 : Fin 15) (tetEdge 0)) := by
  obtain ⟨E, hE⟩ := exists_edgeEquiv_fiveTwo
  obtain ⟨ψ, hψ⟩ := BraidTables.exists_homeomorph_fiveTwoGluing hK
  obtain ⟨φ, hφ⟩ := MarkedGluing.Link.exists_homeomorph joins_fiveTwoFirst isChain_fiveTwo
  obtain ⟨χ, hχ⟩ :=
    MarkedGluing.Link.exists_homeomorph joins_fiveTwoLink isChain_fiveTwoLinks
  have : Nonempty fiveTwo.Tet := ⟨(0 : Fin 15)⟩
  have h : (φ.trans χ).symm.trans ψ ''
      (fiveTwoLinks.getLastD fiveTwoLink).gluing.markedSet = K.carrier := by
    rw [← hψ, ← hχ, ← hφ, Set.image_image, Set.image_image]
    simp
  rw [hE, ← h]
  refine isGluedPair_of_table (m := 15) (τ := .refl (Fin 15)) isClosed_fiveTwo
    eqvGen_cornerStep_fiveTwo (G := (fiveTwoLinks.getLastD fiveTwoLink).gluing) ?_ hE
    (by decide +kernel) _
  unfold fiveTwo
  show ∀ (t : Fin 15) (i : Fin 4), _
  decide +kernel

/-- **The triangulation or its reverse is a one-vertex H-triangulation** of the knot, whatever the
orientation of the sphere. -/
theorem isOneVertexHTriangulation_fiveTwo (hK : Knot.IsFiveTwo K)
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    fiveTwo.IsOneVertexHTriangulation o K (fiveTwo.edge (0 : Fin 15) (tetEdge 0)) ∨
      fiveTwo.reverse.IsOneVertexHTriangulation o K
        (fiveTwo.edge (0 : Fin 15) (tetEdge 0)) :=
  isOneVertexHTriangulation_or_reverse isLinked_fiveTwo (isGluedPair_fiveTwo hK) o

end FurtherProofs.HTriangulationLimit
