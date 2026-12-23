import Canon.Lemmas.FurtherTheory.KnotTriangulations.FigureEight
import Canon.Lemmas.FurtherTheory.KnotTriangulations.Mirror
import Canon.Lemmas.FurtherProofs.HTriangulationLimit.FigureEight
import Canon.Lemmas.FurtherProofs.HTriangulationLimit.GluedPairs

/-!
# The pinched triangulation with the figure-eight knot is an H-triangulation

A chain of starrings joins the pinched triangulation to the small H-triangulation of the knot.

## Main results

* `FurtherProofs.HTriangulationLimit.isOneVertexHTriangulation_figureEight`
-/

open FurtherTheory FurtherTheory.TriangulationSigns QuantisationTheory.FiveTwo QuantumTeichmuller
open scoped Manifold

namespace FurtherProofs.HTriangulationLimit

/-- The first link of the chain. -/
def figureEightLink : MarkedGluing.Link :=
  { isFine := true
    last := 6
    code :=
      [0x480006e402d800e100e1, 0x32704c902e105d2, 0x36c05c900d801e1, 0x47806c9026c0127,
       0x66c05d8039c01d2, 0x6b401c904d802d2, 0xe405b4046c03d2]
    star := 0xeb1
    pieces :=
      [228, 1252, 1508, 2020, 2532, 2788, 3044] }

/-- The other links of the chain. -/
def figureEightLinks : List MarkedGluing.Link := [
  { isFine := false
    last := 3
    code :=
      [0x4800033902d200e100e1, 0x3b402e402d20339, 0x3e401e400c901c9, 0x2e401b401930093]
    star := 0x3331
    pieces :=
      [228, 1481, 2502, 3406, 1249, 2249, 3129] },
  { isFine := true
    last := 7
    code :=
      [0x4800053904d200e100e1, 0x36c02d804d20639, 0x3b404e401d80739, 0x6b402b4016c0539,
       0x7e402e400c901c9, 0x72706c603930093, 0x7b403b4019305c6, 0x4e406b402930527]
    star := 0xd1e1
    pieces :=
      [228, 1508, 1764, 2020, 2276, 3300, 3812, 4068] },
  { isFine := false
    last := 4
    code :=
      [0x4800043901d200e100e1, 0x32703d800c902c9, 0x4b403e401d20439, 0x4e402e401d80127,
       0x3e402b402930093]
    star := 0x33311
    pieces :=
      [228, 2532, 3544, 4472, 1252, 4324, 2183, 3111] },
  { isFine := true
    last := 8
    code :=
      [0x4800063901d200e100e1, 0x52705d800c903c9, 0x6b404c603e10739, 0x7b404d801d202e1,
       0x8b405e403d802c6, 0x8e404e401d80127, 0x82702b407e10093, 0x86c03b4029306e1,
       0x5e404b4076c0627]
    star := 0xb1711
    pieces :=
      [228, 1252, 2276, 2532, 2788, 3300, 4324, 4580, 5092] },
  { isFine := false
    last := 5
    code :=
      [0x4800033601d200e100e1, 0x22702d800c9042d, 0x51e051e01d80127, 0x5b404e404d20087,
       0x5e403e4016303c9, 0x4e403b4024b024b]
    star := 0x333111
    pieces :=
      [228, 1252, 3385, 4406, 5406, 2276, 3288, 4306, 5150] },
  { isFine := true
    last := 9
    code :=
      [0x4800053601d200e100e1, 0x36c02d800c9082d, 0x3b404d801d8072d, 0x42702b4016c062d,
       0x91e091e02d80327, 0x9b407e406d20087, 0x82707c6036305c9, 0x8b405e4026306c6,
       0x9e407b401630627, 0x8e405b4044b044b]
    star := 0x1d11e1
    pieces :=
      [228, 1508, 1764, 2020, 2276, 3300, 4324, 4836, 5092, 5348] },
  { isFine := false
    last := 6
    code :=
      [0x4800023604d200e100e1, 0x31e031e05e40639, 0x3b4058706930087, 0x42702b4014b014b,
       0x6b405e400c90327, 0x6e404e401e40236, 0x5e404b401930239]
    star := 0x3331111
    pieces :=
      [228, 4580, 5592, 6520, 1252, 2276, 6324, 5255, 4135, 3300] },
  { isFine := true
    last := 10
    code :=
      [0x4800023606d200e100e1, 0x51e051e07e40839, 0x42703c60a930087, 0x4b40787089302c6,
       0x5b403b409930227, 0x62704b4014b014b, 0x9b407e400c90527, 0xae406e401e40336,
       0xa6c09d801930339, 0xab406b408d80439, 0x7e409b4086c0239]
    star := 0xe111d11
    pieces :=
      [228, 1252, 2276, 2788, 3044, 3300, 4324, 5348, 6628, 6884, 7140] },
  { isFine := false
    last := 7
    code :=
      [0x4800057203d200e100e1, 0x21e021e04e4066c, 0x32707d2014b014b, 0x72d04e400c90227,
       0x53903e401e406b1, 0x7b406e4008d0493, 0x7e405e404b1016c, 0x6e405b402c90363]
    star := 0x33311111
    pieces :=
      [228, 1252, 5601, 6610, 7538, 2276, 3300, 4324, 6321, 7309, 5177] },
  { isFine := true
    last := 11
    code :=
      [0x4800077203d200e100e1, 0x21e021e04e4086c, 0x3270bd2014b014b, 0xb2d05e400c90227,
       0x66c05d801e408b1, 0x6b403e404d80ab1, 0x73905b4046c09b1, 0xbb409e4008d0693,
       0xa2709c604b1016c, 0xab407e406b108c6, 0xbe409b405b10827, 0xae407b402c90363]
    star := 0x1d1e1111
    pieces :=
      [228, 1252, 2276, 3300, 4580, 4836, 5092, 5348, 6372, 6884, 7140, 7396] },
  { isFine := false
    last := 8
    code :=
      [0x4800047203d200e100e1, 0x21e021e06e40678, 0x32705d2014b014b, 0x52d07d800c90227,
       0x5b408c6008d08e1, 0x73604b402c90363, 0x8b407e401e4019c, 0x8e406e403d80587,
       0x7e406b404e104c6]
    star := 0x333111111
    pieces :=
      [228, 1252, 2276, 3300, 6628, 7640, 8568, 4324, 6324, 8390, 7222, 5348] },
  { isFine := true
    last := 12
    code :=
      [0x4800067205d200e100e1, 0x36c02d808e40978, 0x3b4041e01d80a78, 0x41e02b4016c0878,
       0x52707d2024b034b, 0x72d0bd800c90427, 0x7b40cc6008d0ce1, 0xb3606b404c90563,
       0xa6c09d801e4039c, 0xab40be408d8019c, 0xcb409b4086c029c, 0xce409e405d80787,
       0xbe40ab406e106c6]
    star := 0x11e1111e1
    pieces :=
      [228, 1508, 1764, 2020, 2276, 3300, 4324, 5348, 6628, 6884, 7140, 7396, 8420] },
  { isFine := false
    last := 9
    code :=
      [0x4800037202d200e100e1, 0x22704d20887098d, 0x42d05d800c90127, 0x4b406c6008d06e1,
       0x53603b401c90263, 0x6e4078d02d80487, 0x5e4088d03e103c6, 0x9b408e409e10572,
       0x9e407e401360672, 0x8e407b4017207e1]
    star := 0x3331111111
    pieces :=
      [228, 7652, 8664, 9592, 1252, 2276, 3300, 4324, 9441, 7309, 8237, 5348, 6372] },
  { isFine := true
    last := 12
    code :=
      [0x4800047203d200e100e1, 0x2b405d209870b8d, 0x32701b40a870c8d, 0x52d06d800c90227,
       0x5b407c6008d07e1, 0x63604b401c90363, 0x7e4088d03d80587, 0x6e4098d04e104c6,
       0xcb40ae40be10672, 0xbe40ac601360772, 0xce408e4023609c6, 0x9e40cc6017208e1,
       0xae408b402720bc6]
    star := 0x55111111c1
    pieces :=
      [228, 1764, 2020, 2276, 3300, 4324, 5348, 6372, 7396, 8420, 8932, 9444, 9956] },
  { isFine := false
    last := 8
    code :=
      [0x4800027201d200e100e1, 0x32d04d800c9088d, 0x3b405c6008d05e1, 0x43602b407270163,
       0x5e4068d01d80387, 0x4e4073902e102c6, 0x8b408b407c90472, 0x59306d2032708e4,
       0x6b406b4017207e4]
    star := 0xee1111111
    pieces :=
      [228, 7454, 8526, 1252, 2276, 3300, 4324, 5348, 6372, 8071, 9140, 7878, 8932] },
  { isFine := true
    last := 12
    code :=
      [0x4800027201d200e100e1, 0x32d04d800c90c8d, 0x3b405c6008d06e1, 0x43602b40a270163,
       0x7e4088d01d80387, 0x7270a3906e102c6, 0x76c0b3902e105e1, 0x4e40939066c0527,
       0xcb40cb40bc90472, 0x7930bc60ae10ce4, 0x5930bd8032709e1, 0x69308d20ad809c6,
       0x8b408b4017209e4]
    star := 0x171b11111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 5604, 6116, 6372, 7396, 7652, 7908, 8420] },
  { isFine := false
    last := 9
    code :=
      [0x4800027201d200e100e1, 0x32d04d800c9068d, 0x3b407d8008d08c9, 0x43602b407e10163,
       0x94e058d01d80387, 0x6b406b408720472, 0x5b405b401720978, 0x9b408e402d803e1,
       0x9e407e402d2058d, 0x8e407b4044e069c]
    star := 0x3331111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 7625, 8646, 9550, 5348, 9336, 7267, 8267, 6372] },
  { isFine := true
    last := 13
    code :=
      [0x4800027201d200e100e1, 0x32d04d800c9088d, 0x3b409d8008d0ac9, 0x43602b409e10163,
       0xd4e058d01d80387, 0x72706c60b720472, 0x7b408b40c7205c6, 0x8b406b40a720527,
       0x6b407b401720d78, 0xdb40be402d803e1, 0xc6c0bd802d2078d, 0xcb409e40ad8058d,
       0xde40bb40a6c068d, 0xce409b4044e089c]
    star := 0x1e11d11111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 5860, 6116, 6372, 7396, 8676, 8932, 9188, 9444] },
  { isFine := false
    last := 10
    code :=
      [0x4800027201d200e100e1, 0x32d04d800c9058d, 0x3b406d8008d0ad8, 0x43602b406e10163,
       0x74e089c01d80387, 0x9720ad201720778, 0x7b4088d02d803e1, 0x92d06b4044e059c,
       0xab409e404780672, 0xae408e4058d0763, 0x9e408b405c902d8]
    star := 0x33311111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 8673, 9682, 10610, 5348, 6372, 10465, 8333, 9261, 7396] },
  { isFine := true
    last := 14
    code :=
      [0x4800027201d200e100e1, 0x32d05d800c9078d, 0x3b408d8008d0ed8, 0x43602b408e10163,
       0x6270a9c05e10387, 0x66c0c9c01d804e1, 0x94e0b9c056c0427, 0xd720ed201720978,
       0x9b40a8d02d803e1, 0xd2d08b4064e079c, 0xc270bc604780872, 0xcb40de406780ac6,
       0xeb40bb405780a27, 0xee40be4078d0963, 0xde40cb407c902d8]
    star := 0x11d111b1111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 4580, 5092, 5348, 6372, 7396, 8420, 8932, 9188, 9444, 10468] },
  { isFine := false
    last := 11
    code :=
      [0x4800027201d200e100e1, 0x32d0ad200c9048d, 0x3b405d8008d08d8, 0x97802b405e10163,
       0x77208d201720678, 0x6b409c902d803e1, 0x72d05b40be4049c, 0x8e40bc6048d0663,
       0x7e40ac604c902d8, 0xbb40ae4039c05d2, 0xbe409e401c908c6, 0xae409b406e407c6]
    star := 0x333111111111
    pieces :=
      [228, 1252, 2276, 3300, 9673, 10694, 11598, 4324, 5348, 6372, 9396, 11462, 10294, 7396,
       8420] },
  { isFine := true
    last := 15
    code :=
      [0x4800027201d200e100e1, 0x32d0cd200c9048d, 0x3b405d8008d0ad8, 0xb7802b405e10163,
       0x9720ad201720678, 0x7b40bc902d803e1, 0x82707c60de4049c, 0x8b405b40ee406c6,
       0x92d07b40fe40627, 0xae40dc6048d0863, 0x9e40cc604c902d8, 0xeb40ce4039c05d2,
       0xfe40be401c90ac6, 0xf270ec606e409c6, 0xfb40bb407e40dc6, 0xce40eb408e40d27]
    star := 0xd1111d111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 6372, 6884, 7140, 7396, 8420, 9444, 10468, 11492,
       12004, 12260] },
  { isFine := false
    last := 12
    code :=
      [0x4800027201d200e100e1, 0x32d09d200c9048d, 0x3b405d8008d07d8, 0x87802b405e10163,
       0x67207d201720a39, 0xb7208c902d803e1, 0x7e40ac6048d0c39, 0x6e409c604c902d8,
       0xb3609e4039c05d2, 0xc3608e401c907c6, 0xcb40be4049306c6, 0xce40ae4058d0887,
       0xbe40ab406930987]
    star := 0x3331111111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 10721, 11730, 12658, 6372, 7396, 8420, 9444, 10468,
       11462, 12342] },
  { isFine := true
    last := 15
    code :=
      [0x4800027201d200e100e1, 0x32d0bd200c9048d, 0x3b406d8008d09d8, 0xa7802b406e10163,
       0x77205d801720c39, 0x87209d204d80d39, 0xe720ac902d803e1, 0x8270cc6048d0f39,
       0x9e40dc6058d0727, 0x8e40bc605c902d8, 0xe360be4039c06d2, 0xf360ae401c909c6,
       0xdb40ee4049307c6, 0xfb40cb4059308c6, 0xfe40ce4068d0a87, 0xee40db407930b87]
    star := 0x11c1119161111
    pieces :=
      [228, 1252, 2276, 3300, 4580, 4836, 5348, 6372, 7140, 7396, 8420, 9444, 10980, 11236,
       11492, 12516] },
  { isFine := false
    last := 11
    code :=
      [0x4800027201d200e100e1, 0x32d07d200c90a2d, 0x3b404d8008d05d8, 0x67802b404e10163,
       0x87206c902d803e1, 0xbe407c60be402d8, 0x83607e4039c04d2, 0x93606e401c905c6,
       0x9e40a27048d0687, 0x8e40b270a9c0787, 0x978082701630be4, 0x5e4092705e40ae4]
    star := 0xee1111111111
    pieces :=
      [228, 1252, 2276, 3300, 10694, 11730, 4324, 11047, 12260, 5348, 6372, 7396, 10791, 11911,
       8420, 9444] },
  { isFine := true
    last := 15
    code :=
      [0x4800027201d200e100e1, 0x52d0bd200c90e2d, 0x46c03d8008d08d8, 0x4b406d802d807d8,
       0x5b403b4026c09d8, 0xa7804b406e10163, 0xc720ac903d805e1, 0x96c08d80fe403d8,
       0x9b40bc607d802d8, 0xfe408b4076c04d8, 0xc360be4059c06d2, 0xd360ae401c908c6,
       0xde40e27068d0a87, 0xce40f270e9c0b87, 0xd780c2701630fe4, 0x9e40d2707e40ee4]
    star := 0x111111e11e11
    pieces :=
      [228, 1252, 2532, 2788, 3044, 3300, 4324, 5604, 5860, 6116, 6372, 7396, 8420, 9444, 10468,
       11492] },
  { isFine := false
    last := 12
    code :=
      [0x48000a7201d200e100e1, 0x22d05d200c9082d, 0x4780cd803e10163, 0x67204c90be402e1,
       0x63605e4029c03d2, 0x73604e401c90ad8, 0x7e40827038d0487, 0x6e40927089c0587,
       0x7780627016309e4, 0xc2d07270be108e4, 0xcb40be4008d05d8, 0xce40ae403e409e1,
       0xbe40ab402d80963]
    star := 0x3331111111111
    pieces :=
      [228, 1252, 10724, 11736, 12664, 2276, 3300, 11489, 10441, 12333, 4324, 5348, 6372, 7396,
       8420, 9444] },
  { isFine := true
    last := 15
    code :=
      [0x48000b7201d200e100e1, 0x22d05d200c9082d, 0x4780ed803e10163, 0x67204c90ce402e1,
       0x63605e4029c03d2, 0x73604e401c90bd8, 0x7e40827038d0487, 0x6e40a27089c0587,
       0x7780627016309e4, 0xe2d0ac60ce108e4, 0xf2d07270de109c6, 0xfb40de4008d05d8,
       0xee40dd803e409e1, 0xfe40be40cd80ae1, 0xce40fd802d80963, 0xde40bb40ed80a63]
    star := 0x6615111111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 8420, 9444, 9956, 10468, 11748, 12004,
       12772, 13028] },
  { isFine := false
    last := 11
    code :=
      [0x4800097201d200e100e1, 0x22d05d200c9082d, 0x4780ab103e10163, 0x67204c90ac902e1,
       0x63605e4029c03d2, 0x73604e401c909d8, 0x7e40827038d0487, 0x6e40b1b089c0587,
       0x778062701630ac9, 0xbe10be1008d05d8, 0x2b103d208d20be4, 0x9e109e1071b0ae4]
    star := 0xee1111111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 8420, 10697, 11736, 9444, 10953, 12001,
       11149, 12209] },
  { isFine := true
    last := 15
    code :=
      [0x48000c7202c601e101e1, 0x48000b7202d800e100e1, 0xd7203d201d800c6, 0x42d07d202c90a2d,
       0x6780eb105e10363, 0x87206c90ec904e1, 0x83607e4049c05d2, 0x93606e403c90bd8,
       0x9e40a27058d0687, 0x8e40f1b0a9c0787, 0x978082703630ec9, 0xd270cc6018d07d8,
       0xdb40fe1008d0bc6, 0xfe10cb4028d0b27, 0x4b105d20ad20fe4, 0xde10ce1091b0ee4]
    star := 0x11d111111117
    pieces :=
      [228, 484, 740, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 8420, 9444, 9956, 10212, 10468,
       11492] },
  { isFine := false
    last := 12
    code :=
      [0x12d04d20c27072d, 0x37808b102e10063, 0x57203c908c901e1, 0x53604e4019c02d2,
       0x63603e400c90bd8, 0x6e40727028d0387, 0x5e4091b079c0487, 0x6780527006308c9,
       0x1b102d207d209e4, 0xc2d0ac9061b08e4, 0x10080cb40be40be409d2, 0x10080ce40ae40ae404d8,
       0xbe40ab400270963]
    star := 0x3331111111111
    pieces :=
      [10553, 11574, 12574, 228, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 11492, 10438, 12327,
       8420, 9444] },
  { isFine := true
    last := 15
    code :=
      [0x12d04d20e27072d, 0x37808b102e10063, 0x57203c908c901e1, 0x53604e4019c02d2,
       0x63603e400c90dd8, 0x6e40727028d0387, 0x5e40a1b079c0487, 0x6780527006308c9,
       0x1b102d207d209e4, 0xe2d0bc90ae108e4, 0xf2d0cc9061b09e1, 0x10080eb40cd80de409d2,
       0x10080fb40de40bd80ad2, 0x10080fe40ce40be404d8, 0xf6c0bb400270963, 0xde40cb40e6c0a63]
    star := 0xa163111111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 8420, 9444, 9700, 10724, 10980, 11492,
       12772, 13284] },
  { isFine := false
    last := 11
    code :=
      [0x12d04d20a6c072d, 0x37808b102e10063, 0x57203c908c901e1, 0x53604e4019c02d2,
       0x63603e400c909d8, 0x6e40727028d0387, 0x5e40b1b079c0487, 0x6780527006308c9,
       0x1b102d207d20ae1, 0x10080be10be10ac904d8, 0x2080006c09d208e10be4, 0x208009e109e1061b0ae4]
    star := 0xee1111111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 8420, 10721, 11748, 10953, 12001, 9444,
       11053, 12257] },
  { isFine := true
    last := 15
    code :=
      [0x22707d201e10b2d, 0x26c06d20e6c00e1, 0x32d08d2016c0027, 0x5780cb104e10263,
       0x97205c90cc903e1, 0x93607e4039c04d2, 0x82707c601c90dd8, 0x8b405e400c906c6,
       0xa3607b402c90627, 0xae40b27048d0587, 0x9e40f1b0b9c0887, 0xa78092700630cc9,
       0x3b104d20bd20ee1, 0x10080fe10fe10ec906d8, 0x2080016c0dd20ce10fe4, 0x20800de10de10a1b0ee4]
    star := 0x1111111d111b
    pieces :=
      [228, 484, 996, 1252, 2276, 3300, 4324, 4836, 5092, 5348, 6372, 7396, 8420, 9444, 10468,
       11492] },
  { isFine := false
    last := 12
    code :=
      [0x27806b101e10cc9, 0x37202c906c900e1, 0x3360ac6009c01d2, 0x4e40527018d0287,
       0x3e4091b059c0cb4, 0x47803270a8706c9, 0xb101d205d208e1, 0x100809e109e108c90bd8,
       0x20800b4e07d206e109e4, 0x208007e107e1041b08e4, 0xcb40be4053602c6, 0xce40ae4084e07d8,
       0xbe40ab400d204b4]
    star := 0x3331111111111
    pieces :=
      [10697, 11718, 12622, 228, 1252, 2276, 11492, 10438, 12327, 3300, 4324, 5348, 6372, 7396,
       8420, 9444] },
  { isFine := true
    last := 16
    code :=
      [0x27806b101e110c9, 0x37202c906c900e1, 0x3360cc6009c01d2, 0x4e40527018d0287,
       0x3e40b1b059c10b4, 0x47803270c8706c9, 0xb101d205d209e1, 0x10080be10be10ac90dd8,
       0x20800e4e0ac609e10be4, 0xf4e0ad806e108e1, 0x20800d4e07d209d808c6, 0x208007e107e1041b08e4,
       0x10b40ee4053602c6, 0xf270ec60a4e07d8, 0xfb40ce4084e0dc6, 0x10e40eb4094e0d27,
       0xfe40cb400d204b4]
    star := 0x1d11711111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 8420, 8676, 8932, 9444, 10468, 11492,
       12004, 12260, 12516] },
  { isFine := false
    last := 13
    code :=
      [0x27806b101e10ac9, 0x37202c906c900e1, 0x33609c6009c01d2, 0x4e40527018d0287,
       0x3e4081b059c0ab4, 0x4780327098706c9, 0xb101d205d20c39, 0x100808e108e10d270dd8,
       0x208007e107e1041b0b39, 0xab40b87053602c6, 0xc2709b400d204b4, 0x1040db40ce408930936,
       0xde40be406930a27, 0x10080ce40bb4072707d8]
    star := 0x33311111111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 11577, 12598, 13598, 8420, 9444, 13540,
       11399, 12327, 10468] },
  { isFine := true
    last := 17
    code :=
      [0x27806b101e10cc9, 0x37202c906c900e1, 0x3360bc6009c01d2, 0x4e40527018d0287,
       0x3e40a1b059c0cb4, 0x47803270b8706c9, 0xb101d205d20e39, 0x1008096c08d80f2710d8,
       0x100809b40ae107d80fd8, 0xae108b4076c11d8, 0x208009e108e1041b0d39, 0xcb40d87053602c6,
       0xe270bb400d204b4, 0x10410b40ee40a930b36, 0x11e40de406930c27, 0x1008116c10d8072708d8,
       0x100811b40db40fd807d8, 0xee410b40f6c09d8]
    star := 0xe11111e1111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 6372, 7652, 7908, 8164, 8420, 9444, 10468, 11492,
       12516, 13796, 14052, 14308] },
  { isFine := false
    last := 14
    code :=
      [0x27806b101e109c9, 0x37202c906c900e1, 0x33608c6009c01d2, 0x4e40527018d0287,
       0x3e4071b059c09b4, 0x4780327088706c9, 0xb101d205d20b39, 0x20800e720dd2041b0a39,
       0x9b40a87053602c6, 0xb2708b400d204b4, 0x1040c390be407930836, 0xe2d0ae406930927,
       0x30880eb40de40d630a93, 0x30880ee40ce407c90c2d, 0xde40cb4078d0b63]
    star := 0x333111111111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 6372, 12772, 13784, 14712, 7396, 8420, 9444, 10468,
       11492, 13537, 12489, 14381] },
  { isFine := true
    last := 17
    code :=
      [0x27806b101e10ac9, 0x37202c906c900e1, 0x33609c6009c01d2, 0x4e40527018d0287,
       0x3e4081b059c0ab4, 0x4780327098706c9, 0xb101d205d20c39, 0x208011720fd208e10b39,
       0x10720ed2041b07e1, 0xab40b87053602c6, 0xc2709b400d204b4, 0x1040d390ce407930936,
       0x102d0be406930a27, 0x308811b40fe40e630b93, 0x208010e40fc608c90d2d,
       0x308811e40de407c90ec6, 0xee411c6088d0c63, 0xfe40db4078d10c6]
    star := 0x551111131111111
    pieces :=
      [228, 1252, 2276, 3300, 4324, 5348, 6372, 7396, 7652, 8420, 9444, 10468, 11492, 12516,
       13540, 14052, 14564, 15076] },
  { isFine := false
    last := 13
    code :=
      [0x25201e402b401e403d2, 0x25200e403b400e402d2, 0x1200b401c90dd804d2, 0x1201b400c905e104e1,
       0x67802c903e10ce1, 0x7e408c90ce103e1, 0xb3907d8049c0993, 0x5e40ae406d80d93,
       0x9b40ac90bd805d2, 0x63908b40c9c0b93, 0xb7807e40de408d2, 0x93908d80a9c0693,
       0x9780dc904e105e1, 0x73902d80ae40cd2]
    star := 0x11111111111be1
    pieces :=
      [9393, 11363, 8333, 10348, 13420, 7213, 6201, 1650, 2358, 5198, 12366, 3213, 4252, 120,
       2855, 1912, 2276, 1496] }]

/-- The first link is joined to the table of the small H-triangulation. -/
theorem joins_figureEightLink :
    figureEightLink.Joins (figureEightRest.getLastD figureEightFirst).gluing := by
  decide +kernel

/-- Consecutive links are joined. -/
theorem isChain_figureEightLinks :
    (figureEightLink :: figureEightLinks).IsChain fun l l' => l'.Joins l.gluing := by
  decide +kernel

/-- The triangulation has one vertex. -/
theorem eqvGen_cornerStep_figureEight (x y : figureEight.Tet × Fin 4) :
    Relation.EqvGen (CornerStep figureEight) x y :=
  eqvGen_of_rank (α := Fin 14 × Fin 4) (0, 0)
    (fun x => (![![(0, 0), (3, 0), (3, 1), (2, 2)], ![(0, 0), (2, 0), (2, 1), (3, 2)],
        ![(0, 0), (0, 1), (4, 1), (1, 3)], ![(1, 0), (1, 1), (5, 2), (0, 3)],
        ![(3, 1), (6, 2), (12, 2), (2, 3)], ![(7, 0), (3, 0), (12, 2), (8, 3)],
        ![(7, 0), (11, 2), (9, 1), (9, 2)], ![(10, 0), (13, 0), (6, 1), (6, 3)],
        ![(11, 0), (5, 0), (5, 1), (11, 3)], ![(8, 0), (11, 0), (11, 1), (8, 2)],
        ![(13, 0), (7, 1), (8, 1), (7, 3)], ![(10, 0), (8, 2), (10, 1), (6, 2)],
        ![(9, 0), (5, 0), (9, 3), (5, 3)], ![(2, 0), (12, 0), (12, 1), (10, 3)]] :
        Fin 14 → Fin 4 → Fin 14 × Fin 4) x.1 x.2)
    (fun x => (![![0, 3, 4, 9], ![1, 2, 5, 9], ![1, 4, 8, 10], ![2, 3, 8, 10], ![4, 7, 7, 11],
        ![5, 3, 7, 9], ![5, 6, 6, 7], ![4, 3, 7, 8], ![5, 6, 4, 8], ![6, 5, 6, 5], ![3, 4, 7, 9],
        ![4, 5, 5, 7], ![7, 6, 6, 10], ![2, 8, 7, 10]] :
        Fin 14 → Fin 4 → ℕ) x.1 x.2)
    (by unfold CornerStep figureEight; decide +kernel) x y

/-- Any two tetrahedra are linked by glued sides. -/
theorem isLinked_figureEight : IsLinked figureEight :=
  isLinked_of_rank (0 : Fin 14) (![0, 1, 3, 2, 1, 0, 1, 3, 0, 1, 1, 0, 1, 2] : Fin 14 → Fin 4)
    (![0, 1, 1, 1, 2, 2, 3, 3, 3, 4, 3, 4, 3, 2] : Fin 14 → ℕ) (by
      show ∀ t : Fin 14, _
      unfold figureEight
      decide +kernel)

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The triangulation is glued to the pair** of the sphere and the knot. -/
theorem isGluedPair_figureEight (hK : K.IsotopicB Knot.figureEight.toSphere) :
    IsGluedPair figureEight K.carrier (figureEight.edge (0 : Fin 14) (tetEdge 0)) := by
  obtain ⟨E, hE⟩ := exists_edgeEquiv_figureEight
  obtain ⟨ψ, hψ⟩ := BraidTables.exists_homeomorph_figureEightGluing hK
  obtain ⟨φ, hφ⟩ := MarkedGluing.Link.exists_homeomorph joins_figureEightFirst isChain_figureEight
  obtain ⟨χ, hχ⟩ :=
    MarkedGluing.Link.exists_homeomorph joins_figureEightLink isChain_figureEightLinks
  have : Nonempty figureEight.Tet := ⟨(0 : Fin 14)⟩
  have h : (φ.trans χ).symm.trans ψ ''
      (figureEightLinks.getLastD figureEightLink).gluing.markedSet = K.carrier := by
    rw [← hψ, ← hχ, ← hφ, Set.image_image, Set.image_image]
    simp
  rw [hE, ← h]
  refine isGluedPair_of_table (m := 14) (τ := .refl (Fin 14)) isClosed_figureEight
    eqvGen_cornerStep_figureEight (G := (figureEightLinks.getLastD figureEightLink).gluing) ?_ hE
    (by decide +kernel) _
  unfold figureEight
  show ∀ (t : Fin 14) (i : Fin 4), _
  decide +kernel

/-- **The triangulation or its reverse is a one-vertex H-triangulation** of the knot, whatever the
orientation of the sphere. -/
theorem isOneVertexHTriangulation_figureEight (hK : K.IsotopicB Knot.figureEight.toSphere)
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    figureEight.IsOneVertexHTriangulation o K (figureEight.edge (0 : Fin 14) (tetEdge 0)) ∨
      figureEight.reverse.IsOneVertexHTriangulation o K
        (figureEight.edge (0 : Fin 14) (tetEdge 0)) :=
  isOneVertexHTriangulation_or_reverse isLinked_figureEight (isGluedPair_figureEight hK) o

end FurtherProofs.HTriangulationLimit
